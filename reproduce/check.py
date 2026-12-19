"""Cross-check the two illustrations, the limiting scalar law and sign bounds."""
from fractions import Fraction as F
from pathlib import Path
import math
import sys
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
import scipy

from enclose import certify
from limits import (K, b, BETA, LAMBDA_C, CHI, SCALE, THETA_ZERO, compute,
                    left, phi, rate, target, velocity)


def rational_bounds():
    """Worst endpoints of the elementary estimates in Appendix A."""
    k = F(128)
    b0 = F(49, 100)
    assert F(1, 2) - 1/k > b0
    assert F(1, 2) - 3/(k * (k+3)) > F(499, 1000)
    assert F(1, 2) + 1/(k-1) < F(508, 1000)
    assert (k/(k+3+1/b0))**3 > F(7, 8)
    assert (k/(k-1))**3 < F(103, 100)
    assert 3*(k/(k-1))**4 < F(31, 10)

    def h_squared(v_squared, bound, gsum):
        return (4*gsum)**2 * v_squared / (1-3*bound*v_squared+3*bound*v_squared**2)**2

    for vs in [F(1, 3), F(1)]:
        assert h_squared(vs, b0, F(499, 1000)) > F(5, 3)**2
    assert h_squared(F(2, 3), F(1, 2), F(508, 1000)) < F(5, 2)**2
    assert h_squared(F(4, 3), F(1, 2), F(499, 1000)) > F(4, 3)**2
    assert h_squared(F(1), b0, F(508, 1000)) < F(21, 10)**2
    for p in (F(50, 113), F(15, 23)):
        assert p >= F(2, 5) and p*(1-p) >= F(2, 9)
    upper = (F(103, 100)*16*k/(4*b0*(k-1)**2) +
             F(31, 20) * (F(2, 5)*4 + F(3, 5)*F(27, 4)))
    assert upper < 9
    # At the endpoint s=2/sqrt(3), 3s>3.  A lower Taylor bound for
    # exp(3) suffices to prove 1-exp(-3s) > 4s/5 there.
    exp3_low = sum(F(3**j, math.factorial(j)) for j in range(6))
    assert (1-1/exp3_low)**2 > F(64, 75)
    assert (F(1, 3)-F(1, 5))**2 > F(16, 15**2*5)
    gap = F(7, 90) - 9/k
    assert gap > 0
    print("Appendix A: endpoint inequalities pass, gap at K=128 =", gap)


def independent_return(radius):
    """A direct nested quadrature in unscaled T, without the IVP or dense output."""
    def integrate(fun, lo, hi):
        return quad(fun, lo, hi, epsabs=1e-16, epsrel=3e-14, limit=100)[0]

    def gamma(z):
        g = 1 / (K - 1 + (z-1)**2)
        return 2 * (b + g) * (2-z) / (1-b*(z-z*z/3))

    def primitive(z):
        return integrate(gamma, 0., z)

    def flux(z):
        g = 1 / (K - 1 + (z-1)**2)
        return math.exp(primitive(z)) * gamma(z) * g*g/(b+g)

    lo = brentq(lambda z: z*z-z**3/3 - radius**2*(1-radius/3),
                -1., 0., xtol=1e-15)
    vp = integrate(flux, 0., radius)
    vm = integrate(flux, 0., lo)
    ep, em = math.exp(primitive(radius)), math.exp(primitive(lo))
    return (em * vp - ep * vm) / (ep-em)


def check_data():
    data = Path(__file__).resolve().parent / "data"
    rise = np.loadtxt(data / "rise.csv", delimiter=",", skiprows=1)
    widths = np.loadtxt(data / "width.csv", delimiter=",", skiprows=1)
    assert rise.shape == (569, 6)
    assert widths.shape == (151, 6)
    z, x, y, clock, qhat, that = rise.T
    assert np.max(abs(y - (x-x**3/3))) < 1e-14
    assert np.max(abs(x - z + 1)) < 1e-14
    assert np.max(abs(target(z) - qhat)) < 1e-12
    assert abs(y[0] - y[-1]) < 1e-14
    assert abs(that[0] - that[-1]) < 1e-12
    assert np.min(np.diff(z)) > 0 and np.min(np.diff(clock)) > 0
    # On the open fast return the limiting mean voltage moves left.
    interior = x[1:-1]
    assert np.max(interior - interior**3/3 - y[-1]) < 0
    assert np.min(velocity(z)) > 0 and np.min(rate(z)) > 0
    assert abs(widths[0, 2] - THETA_ZERO) < 1e-18
    assert np.max(abs(widths[:, 0] - np.arange(151)/100)) < 3e-16
    assert np.min(np.diff(widths[:, 4])) > 0
    assert np.max(np.diff(widths[:, 2])) < 0
    assert abs(clock[-1] - quad(lambda v: 1/velocity(v), z[0], z[-1])[0]) < 2e-11
    assert abs(z[-1] - z[0] - 3*(1+math.sqrt(5))/4) < 3e-15
    checks = []
    for n in (1, 5, 25, 50, 75, 100, 125, 150):
        radius, length, tau, q, width, duration = widths[n]
        ans = compute(radius, 2e-11, 1e-13)
        direct = independent_return(radius)
        assert abs(phi(-length)-phi(radius)) < 3e-15
        assert abs(left(radius)-length) < 1e-15 and 0 < q < 1
        assert abs(q - ans.q) < 3e-11
        assert abs(duration - ans.slow_time) < 3e-11
        assert abs(width - ans.width) < 3e-11
        assert abs(width - LAMBDA_C*CHI*(THETA_ZERO-tau)/BETA**2) < 3e-14
        assert abs(tau - direct) < 1e-16
        checks.append((abs(width - ans.width), abs(tau-direct)))
    cert = certify(52)
    for key, v in (("-L", z[0]), ("tau", widths[-1, 2]), ("width", widths[-1, 4])):
        a, b_ = cert[key]
        diff = max(abs(float(a)-v), abs(float(b_)-v))
        assert diff < (1e-16 if key == "tau" else 2e-13)
        print(f"{key}: float vs. rounded enclosure endpoints, max error {diff:.3e}")
    assert abs(that[np.flatnonzero(z == 0)[0]] / SCALE + THETA_ZERO -
               widths[-1, 2]) < 1e-17
    print("569 points on the rise, 151 width points. Eight cross-check radii.")
    print("max change in C with relaxed IVP tolerances: %.3e" % max(x[0] for x in checks))
    print("max difference in tau vs. independent quadrature: %.3e" % max(x[1] for x in checks))
    print("Numerical checks pass. These are diagnostics on limiting equations.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    print("Python", sys.version.split()[0], "NumPy", np.__version__, "SciPy", scipy.__version__)
    rational_bounds()
    check_data()

