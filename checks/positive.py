"""Additional numerical check of (4.4) at the three positive inputs.

Run as python3 checks/positive.py. Uses mpmath only. Computes the frozen
density, a polynomial weak solution of the Poisson equation, and a Chebyshev
collocation solution of the scalar return. No finite-epsilon claims.
"""
from functools import lru_cache

import mpmath as mp

mp.mp.dps = 52
K = mp.mpf(128)
b = mp.mpf(127) / 256


@lru_cache(None)
def hermite_rule(n):
    x, w = mp.gauss_quadrature(n, "hermite")
    # Standard normal variable t = sqrt(alpha) u.
    return tuple((mp.sqrt(2)*node, weight) for node, weight in zip(x, w))


class Frozen:
    def __init__(self, d, n):
        self.sigma = mp.sqrt(d)
        self.nodes = hermite_rule(n)

    def evaluate(self, x, degree=4):
        """Newton iteration for the tilt. Return Phi, first derivative and moments."""
        alpha = K-1+x*x
        scale = mp.sqrt(alpha)
        sigma = self.sigma
        uw = []
        for t, w in self.nodes:
            u = t/scale
            uw.append((u, w * mp.exp(-sigma*x*u**3/3 - sigma**2*u**4/12)))
        h = sigma*x/alpha
        for _ in range(12):
            w0 = [w * mp.exp(h*u) for u, w in uw]
            w1 = [p*u for p, (u, _) in zip(w0, uw)]
            correction = mp.fsum(w1) / mp.fsum(p*u for p, (u, _) in zip(w1, uw))
            if abs(correction) < mp.mpf("1e-45"):
                break
            h -= correction
        else:
            raise ArithmeticError("centering failed")
        mass = mp.fsum(w0)
        powers = [mp.mpf(1)]
        for _ in range(degree):
            w0 = [p*u for p, (u, _) in zip(w0, uw)]
            powers.append(mp.fsum(w0)/mass)
        height = x - x**3/3 - sigma*h
        return height, K-1/powers[2], powers

    def fold(self):
        xf = mp.findroot(lambda x: self.evaluate(x, 2)[1], -1)
        yf, _, m = self.evaluate(xf)
        return xf, yf, b*yf-xf, m


def correlation(x, moments, degree):
    """Test the weak equation with (sqrt(alpha) u)^j, j=1,...,degree."""
    alpha = K-1+x*x
    scale = mp.sqrt(alpha)
    m = [moment*scale**k for k, moment in enumerate(moments)]
    # Matrix of derivative inner products and right side -pi(u w).
    mat = mp.matrix(degree)
    rhs = mp.matrix(degree, 1)
    for i in range(degree):
        rhs[i] = -m[i+2]/scale
        for j in range(degree):
            mat[i, j] = (i+1)*(j+1)*alpha*m[i+j]
    c = mp.fdot(rhs, mp.lu_solve(mat, rhs))
    assert c > moments[2]**2
    return c


def crossing(model, radius, xf, yf, degree, N):
    """Solve T' + Gamma T = Gamma Theta with equal endpoint values."""
    height = model.evaluate(xf + radius, 2)[0]
    left = mp.findroot(lambda z: model.evaluate(xf+z, 2)[0]-height,
                       -radius)
    assert -1 < left < 0
    z = [(left+radius+(radius-left)*mp.cos(i*mp.pi/N))/2 for i in range(N+1)]
    w = [mp.mpf(-1)**i / (2 if i in (0, N) else 1) for i in range(N+1)]
    mat = mp.matrix(N+1)
    rhs = mp.matrix(N+1, 1)
    for i in range(N):
        for j in range(N+1):
            if j != i:
                mat[i, j] = w[j]/(w[i]*(z[i]-z[j]))
        x = xf + z[i]
        phi, slope, m = model.evaluate(x, 2*degree)
        g = m[2]
        c = correlation(x, m, degree)
        inv_speed = slope / (z[i]-b*(phi-yf))
        assert inv_speed > 0
        mat[i, i] = -mp.fsum(mat[i, j] for j in range(N+1)) + 2*(b+g)*inv_speed
        rhs[i] = 2*c*inv_speed
    mat[N, N], mat[N, 0] = 1, -1
    T = mp.lu_solve(mat, rhs)
    # These two radii and grids miss z=0. Interpolate there.
    assert min(map(abs, z)) > mp.mpf("1e-20")
    weights = [wi/zi for wi, zi in zip(w, z)]
    return mp.fdot(weights, T)/mp.fsum(weights)


def evaluate(d, n, degree, N, delta):
    model = Frozen(d, n)
    xf, yf, _, m = model.fold()
    slope = (Frozen(d+delta, n).fold()[2] - Frozen(d-delta, n).fold()[2])/(2*delta)
    g = m[2]
    gp = m[3]/(model.sigma*g)
    # Differentiate pi(u^j) in x using (m_{j+1}/g - j m_{j-1}) / sqrt(D).
    gpp = (m[4]/g**2 - 3 - m[3]**2/g**3) / d
    speed = g**2 / gp
    chi = ((b+2*g)*gp - speed*gpp) / 2
    assert slope > 0 and chi > 0
    first, last = [crossing(model, R, xf, yf, degree, N)
                   for R in (mp.mpf("0.25"), mp.mpf("1.5"))]
    return d*chi*(first-last)/slope


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    print("mpmath", mp.__version__, "working decimal digits", mp.mp.dps)
    print("D*, Hermite nodes, trial degree, return degree, derivative step, width/eps")
    for value in ("1e-5", "1e-3", "1e-2"):
        ans = []
        for n, degree, N, step in [(28, 5, 22, "1e-10"), (44, 9, 36, "1e-10"),
                                   (44, 9, 36, "1e-13"), (52, 12, 46, "1e-13")]:
            result = evaluate(mp.mpf(value), n, degree, N, mp.mpf(step))
            print(value, n, degree, N, step, mp.nstr(result, 20), flush=True)
            ans.append(result)
        assert abs(ans[0]/ans[-1]-1) < mp.mpf("1e-9")
        assert max(abs(a/ans[-1]-1) for a in ans[1:3]) < mp.mpf("1e-15")
    print("Positive limiting coefficients only. No numerical threshold is assumed.")
