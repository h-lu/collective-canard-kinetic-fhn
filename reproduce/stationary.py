"""Diagnostic for the width formula at positive *limiting* D.

This is numerical quadrature of the analytic coefficient, not a PDE solver.
No particular positive input is asserted to lie below the unspecified small-D
threshold. The executable examples check consistency as D approaches zero.
"""
from dataclasses import dataclass
from functools import lru_cache
import math

import numpy as np
from numpy.polynomial import legendre as lg
from scipy.optimize import brentq

from limits import BETA, CHI, K, b, compute


@dataclass(frozen=True)
class Stationary:
    height: float
    slope: float
    second: float
    third: float
    g: float
    correlation: float
    phi_D: float
    g_D: float


class Population:
    """Quadrature in scaled voltage t=sqrt(K-1+x^2) u."""

    def __init__(self, diffusivity, n_voltage=80, cutoff=12., n_z=32):
        if diffusivity <= 0:
            raise ValueError("Use limits.py when the diffusivity is zero.")
        if n_voltage % 2 or n_voltage < 2:
            raise ValueError("Use an even number of voltage quadrature points.")
        self.D = diffusivity
        self.sigma = math.sqrt(diffusivity)
        nodes, weights = lg.leggauss(n_voltage)
        self.t = nodes * cutoff
        self.w = weights * cutoff
        # On each side integrate the closer tail in the scalar Poisson formula.
        tail_half = (cutoff - np.abs(self.t))[:, None] / 2
        self.tail = (np.abs(self.t)[:, None] +
                     tail_half*(1+nodes[None, :])) * np.sign(self.t[:, None])
        self.wtail = tail_half * weights[None, :]
        self.z_nodes, self.z_w = lg.leggauss(n_z)
        self.V = lg.legvander(self.z_nodes, n_z - 1)
        self.max_center_error = 0.
        self.max_poisson_error = 0.
        self.min_excess = math.inf
        self.xf = brentq(lambda x: self.freeze(x).slope, -1.15, -0.85,
                         xtol=5e-15)
        self.fold = self.freeze(self.xf)
        self.yf = self.fold.height
        self.af = b * self.yf - self.xf
        f2, f3 = self.fold.second, self.fold.third
        # Implicit differentiation of g=1/K at the fold.
        dx_dD = -self.fold.g_D / (f2 * self.fold.g**2)
        self.afprime = b * self.fold.phi_D - dx_dD
        self.chi = (b*f2 - f3/f2) / (2*K**2)

    @lru_cache(maxsize=2048)
    def freeze(self, x):
        sigma = self.sigma
        alpha = K - 1 + x*x
        root = math.sqrt(alpha)
        u = self.t / root

        def log_density(t, h):
            v = t / root
            return -t*t/2 - sigma*x*v**3/3 - sigma**2*v**4/12 + h*v

        h = 0.
        for _ in range(12):
            logp = log_density(self.t, h)
            w = self.w * np.exp(logp)
            w /= w.sum()
            mean = w @ u
            if abs(mean) < 1e-16:
                break
            h -= mean / (w @ (u*u) - mean**2)
        else:
            raise ArithmeticError("Centering Newton iteration failed")
        self.max_center_error = max(self.max_center_error, abs(mean))
        # Differentiate the normalized centered density at fixed u. These
        # score formulas avoid dividing the fourth cumulant by small D.
        g = w @ (u*u)
        H = -x*u**2 - sigma*u**3/3
        h_x = -(w @ (u*H))/g
        score = H + h_x * u
        g_x = w @ ((u*u-g)*score)
        curvature = score**2 - u**2
        curvature -= (w @ (u*curvature))/g * u
        g_xx = w @ ((u*u-g)*curvature) - 2*(w @ score)*g_x
        ex = -x*u**3/3 - sigma*u**4/6
        h_sigma = -(w @ (u*ex))/g
        g_D = w @ ((u*u-g)*(ex+h_sigma*u)) / (2*sigma)
        phi_D = -h/(2*sigma) - h_sigma/2

        ratio = np.exp(log_density(self.tail, h)-logp[:, None])
        deriv = -np.sum(self.wtail*np.abs(self.tail)*ratio, axis=1) / alpha
        c = w @ (deriv*deriv)
        self.max_poisson_error = max(self.max_poisson_error, abs(w @ deriv + g))
        self.min_excess = min(self.min_excess, c-g*g)
        # The difference K-1/g loses significant digits at the fold. Use
        # d(f-sigma*h)/dx for root finding, and check the exact identity.
        slope = (1-x)*(1+x) - sigma*h_x
        assert abs(slope - (K-1/g)) < 5e-12
        return Stationary(x-x**3/3-sigma*h, slope, g_x/g**2,
                          g_xx/g**2 - 2*g_x**2/g**3, g, c, phi_D, g_D)

    def propagate(self, end):
        """Integrating factor and centered source from 0 to either endpoint."""
        Z = end * (1+self.z_nodes)/2
        P = [self.freeze(self.xf+z) for z in Z]
        theta0 = self.fold.correlation/(b+self.fold.g)
        rate = np.array([2*(b+p.g)*p.slope/(z-b*(p.height-self.yf))
                         for z,p in zip(Z,P)])
        theta = np.array([p.correlation/(b+p.g) for p in P])
        if rate.min() <= 0:
            raise ArithmeticError("Expected a positive rate per voltage")
        # Integrate the Legendre interpolant of the rate at the same nodes.
        coef = (self.V.T @ (rate*self.z_w)) * (np.arange(len(Z))+.5)
        integral = lg.legint(coef, lbnd=-1, scl=end/2)
        J = lg.legval(self.z_nodes, integral)
        J_end = lg.legval(1., integral)
        source = end/2 * (self.z_w @ (np.exp(J)*rate*(theta-theta0)))
        return math.exp(J_end), source

    def solve(self, radius):
        height = self.freeze(self.xf+radius).height
        length = brentq(lambda L: self.freeze(self.xf-L).height-height,
                         0., 1.1, xtol=1e-14)
        u_left, v_left = self.propagate(-length)
        u_right, v_right = self.propagate(radius)
        theta0 = self.fold.correlation/(b+self.fold.g)
        tau = theta0 + (u_left*v_right-u_right*v_left)/(u_right-u_left)
        return tau


def diagnostic():
    print("Limiting scalar quadratures only. Positive D inputs are illustrative.")
    print(f"{'D':>9} {'a_f(D)':>16} {'a_f prime':>15} {'chi':>15} {'width / eps':>15}")
    first, last = .25, 1.5
    ref = CHI * (compute(first).tau-compute(last).tau) / BETA
    for D in [1e-5, 1e-3, 1e-2]:
        values = []
        for nv, cutoff, nz in ((64, 10., 24), (88, 12., 36)):
            pop = Population(D, nv, cutoff, nz)
            width = D*pop.chi*(pop.solve(first)-pop.solve(last))/pop.afprime
            values.append(width)
            assert pop.max_center_error < 2e-16
            assert pop.max_poisson_error < 5e-14
            assert pop.min_excess > -1e-16
            assert abs(pop.fold.g - 1/K) < 1e-15
        assert abs(values[0]/values[1]-1) < 1e-6 and width > 0
        change = min(D/2, 1e-3)
        # Compare the analytic derivative with a central difference of a_f.
        secant = (Population(D+change).af - Population(D-change).af)/(2*change)
        assert abs(secant/pop.afprime-1) < 1e-5
        print(f"{D:9.2e} {pop.af:16.12f} {pop.afprime:15.8e} "
              f"{pop.chi:15.8e} {width:15.8e}")
        print(f"  max |pi psi_1' + g| {pop.max_poisson_error:.3e}, "
              f"relative grid change {abs(values[0]/values[1]-1):.2e}, "
              f"slope check {abs(secant/pop.afprime-1):.2e}")
        if D == 1e-5:
            assert abs(width / (D*ref) - 1) < 1e-4
    print("Radii 0.25 and 1.5. Theorem 4.1 gives no numerical upper bound on D_*.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    diagnostic()

