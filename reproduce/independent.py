"""Cross-check the positive diffusivity diagnostics by a separate calculation.

The two fold equations are solved simultaneously at 40 decimal digits.
The rise uses a uniform voltage grid, two tail antiderivatives by Simpson's rule
and an affine initial value problem.  This is a consistency check on the
limiting equations.  Only the zero-limit example in enclose.py is certified.
"""
from functools import lru_cache

import mpmath as mp
import numpy as np
from scipy.integrate import cumulative_simpson, simpson, solve_ivp
from scipy.optimize import brentq


K = 128
B = 127 / 256
R1, R2 = 0.25, 1.5
HALF = 2048
U = np.linspace(-1., 1., 2*HALF+1)
DU = U[1]-U[0]
U2, U3, U4 = U*U, U**3, U**4


def integral(y):
    return simpson(y, dx=DU)


@lru_cache(maxsize=1024)
def scalar(x, diffusivity):
    """Integrate the centered voltage law in u, truncated to [-1,1]."""
    sigma = np.sqrt(diffusivity)
    exponent = -(K-1+x*x)*U2/2 - x*sigma*U3/3 - diffusivity*U4/12
    h = brentq(lambda v: integral(U*np.exp(exponent+v*U)), -.1, .1, xtol=1e-16)
    density = np.exp(exponent+h*U)
    density /= integral(density)
    g = integral(U2*density)
    # With zero mean, either tail gives the same Poisson numerator.
    source = U*density
    flux = np.empty_like(U)
    flux[:HALF+1] = cumulative_simpson(source[:HALF+1], dx=DU, initial=0)
    flux[HALF:] = -cumulative_simpson(source[HALF:][::-1], dx=DU, initial=0)[::-1]
    correlation = integral(flux**2/density)
    return x-x**3/3-sigma*h, K-1/g, g, correlation


def fold_coefficients(diffusivity):
    """Compute a_f' and chi by differencing high-precision quadratures."""
    with mp.workdps(40):
        d = mp.mpf(str(diffusivity))
        nodes, weights = gauss_rule()

        def weighted(x, h, D):
            sigma = mp.sqrt(D)
            return [w*mp.exp(-(K-1+x*x)*u*u/2-sigma*x*u**3/3-D*u**4/12+h*u)
                    for u, w in zip(nodes, weights)]

        def fold(D):
            def equations(x, h):
                masses = weighted(x, h, D)
                center = mp.fsum(u*w for u, w in zip(nodes, masses))
                slope = mp.fsum((K*u*u-1)*w for u, w in zip(nodes, masses))
                return center, slope

            x, h = mp.findroot(equations, (-1, 0), tol=mp.mpf("1e-32"))
            y = x-x**3/3-mp.sqrt(D)*h
            return x, y, B*y-x

        def slope(x):
            def mean(h):
                return mp.fsum(u*w for u, w in zip(nodes, weighted(x, h, d)))

            h = mp.findroot(mean, 0, tol=mp.mpf("1e-32"))
            masses = weighted(x, h, d)
            return K-mp.fsum(masses)/mp.fsum(u*u*w for u, w in zip(nodes, masses))

        xf, yf, _ = fold(d)
        dx, dd = mp.mpf("1e-6"), mp.mpf("1e-7")
        p, m = slope(xf+dx), slope(xf-dx)
        assert abs(slope(xf)) < mp.mpf("1e-28")
        second, third = (p-m)/(2*dx), (p+m)/dx**2
        chi = (B*second-third/second)/(2*K*K)
        afprime = (fold(d+dd)[2]-fold(d-dd)[2])/(2*dd)
        return tuple(map(float, (xf, yf, second, chi, afprime)))


@lru_cache(maxsize=1)
def gauss_rule():
    # Called only within the 40-digit context above.
    return mp.gauss_quadrature(100, "legendre")


def compute(diffusivity):
    xf, yf, second, chi, afprime = fold_coefficients(diffusivity)
    _, _, g0, c0 = scalar(xf, diffusivity)
    theta0 = c0/(B+g0)

    def rhs(z, y):
        height, slope, g, c = scalar(xf+z, diffusivity)
        # At the fold z=0 the ratio tends to Phi''.
        ratio = slope/(z-B*(height-yf)) if abs(z) > 1e-9 else second
        gamma = 2*(B+g)*ratio
        return -gamma*y[0], gamma*(c/(B+g)-theta0-y[1])

    def tau(radius):
        target = scalar(xf+radius, diffusivity)[0]
        left = brentq(lambda z: scalar(xf+z, diffusivity)[0]-target, -1., 0.)
        sol = solve_ivp(rhs, (left, radius), [1., 0.], method="DOP853",
                        rtol=1e-11, atol=1e-17, dense_output=True)
        if not sol.success:
            raise ArithmeticError(sol.message)
        q, source = sol.y[:, -1]
        at_zero, particular = sol.sol(0.)
        return theta0+particular+at_zero*source/(1-q)

    t1, t2 = tau(R1), tau(R2)
    return diffusivity*chi*(t1-t2)/afprime, t1, t2, afprime, chi


def compare():
    from stationary import Population

    for d in (1e-5, 1e-3, 1e-2):
        width, t1, t2, afprime, chi = compute(d)
        ref = Population(d, 88, 12., 36)
        v1, v2 = ref.solve(R1), ref.solve(R2)
        reference = d*ref.chi*(v1-v2)/ref.afprime
        relative = abs(width/reference-1)
        err = max(abs(t1-v1), abs(t2-v2))
        print(f"D={d:g}  width/eps={width:.12e}  relative difference={relative:.3e}")
        print(f"  max absolute tau difference={err:.3e}  "
              f"relative differences in a_f' and chi={abs(afprime/ref.afprime-1):.3e}, "
              f"{abs(chi/ref.chi-1):.3e}")
        assert err < 5e-15 and relative < 2e-5
        assert abs(afprime/ref.afprime-1) < 2e-6 and abs(chi/ref.chi-1) < 2e-6


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    compare()
