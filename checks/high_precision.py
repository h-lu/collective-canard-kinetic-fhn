"""Independently check both limiting tables and the frozen curves in §9.5.

Run with python3 checks/high_precision.py (mpmath only).
These are high-precision numerical tests. Appendix B and reproduce/enclose.py
provide the rigorous enclosure for the one limiting example.
"""
import csv
from functools import lru_cache
from pathlib import Path

import mpmath as mp

mp.mp.dps = 65
K = mp.mpf(128)
b = mp.mpf(127) / 256
scale = b * K**3 / 2
data = Path(__file__).resolve().parents[1] / "reproduce" / "data"


def A(z):
    return K - 2*z + z*z


def P(z):
    return 1 - b*z + b*z*z/3


# Upper half-plane poles of Gamma_0 and 1/B_0. For real z in the
# integration interval the logarithms below use the principal branch.
ra = 1 + mp.j * mp.sqrt(K-1)
rp = mp.mpf(3)/2 + mp.j * mp.sqrt(3/b - mp.mpf(9)/4)
clock_residue = (2-rp) / (b*(2*rp/3-1))
residue_a = (4-2*ra) / ((2*ra-2)*P(ra))
residue_p = 2*(b + 1/A(rp))*clock_residue


def clock(z):
    return 2 * mp.re(clock_residue * mp.log(1-z/rp))


def U(z):
    primitive = residue_a*mp.log(1-z/ra) + residue_p*mp.log(1-z/rp)
    return mp.exp(2 * mp.re(primitive))


@lru_cache(None)
def rule(order, family):
    x, w = mp.gauss_quadrature(order, family)
    return tuple(zip(x, w))


def V(z, n):
    def rhs(u):
        return U(u) * (4-2*u) / (A(u)**2 * P(u))

    return z/2 * mp.fsum(w*rhs(z*(1+x)/2) for x, w in rule(n, "legendre"))


def theta(z):
    return 1 / (A(z)*(1+b*A(z)))


def width_data(R, n):
    if not R:
        return R, R, theta(0), mp.mpf(1), R, R
    left = (3-R-mp.sqrt(3*(3-R)*(1+R))) / 2
    ul, ur = U(left), U(R)
    tau = (ul*V(R, n) - ur*V(left, n)) / (ur-ul)
    beta = (b-mp.mpf("0.5"))/K + 1/K**2
    factor = (1+2*b)**2 / (16*K**2*beta**2)
    return R, -left, tau, ul/ur, factor*(theta(0)-tau), clock(R)-clock(left)


def rise_data(z, left, tau, n):
    x = z - 1
    solution = (tau + V(z, n)) / U(z)
    return (z, x, x - x**3/3, clock(z) - clock(left),
            scale*(theta(z)-theta(0)), scale*(solution-theta(0)))


def compare_table(name, evaluate, size, tolerances):
    with (data / (name + ".csv")).open(newline="") as file:
        rows = csv.reader(file)
        headings = next(rows)
        discrepancies = []
        for i, row in enumerate(rows):
            obs = tuple(map(mp.mpf, row))
            ref = evaluate(i, obs[0])
            assert len(ref) == len(obs) == len(headings) == len(tolerances)
            discrepancies.append([abs(a-b_) for a, b_ in zip(obs, ref)])
    assert len(discrepancies) == size
    print(name, size, "rows, maximum absolute discrepancies by column")
    for heading, col, tol in zip(headings, zip(*discrepancies), tolerances):
        print(f"  {heading:10s}", mp.nstr(max(col), 6))
        assert max(col) < tol


def tables():
    R = mp.mpf("1.5")
    end = [width_data(R, n) for n in (24, 32, 48, 64)]
    print("R = 1.5, nodes 24/32/48/64")
    for row in end:
        print("  C =", mp.nstr(row[4], 38))
    assert abs(end[-2][4]-end[-1][4]) < mp.mpf("1.e-40")
    assert mp.mpf("0.0167585455661211400006") < end[-1][4] < mp.mpf("0.0167585455661211400007")
    _, length, tau, _, _, _ = end[-1]
    compare_table("width", lambda i, _: width_data(mp.mpf(i)/100, 32), 151,
                  (1e-15, 1e-14, 1e-17, 1e-12, 1e-13, 1e-12))
    compare_table("rise", lambda _, z: rise_data(z, -length, tau, 32), 569,
                  (1e-60, 1e-14, 1e-14, 1e-12, 1e-12, 1e-10))


def folded_curves(d, n):
    """Compare centering plus K Var(u)=1 to the Gaussian fold condition."""
    sigma = mp.sqrt(d)

    def moments(x, h):
        factor = mp.sqrt(2 / (K-1+x*x))
        pairs = []
        for t, weight in rule(n, "hermite"):
            u = factor*t
            pairs.append((u, weight*mp.exp(h*u-sigma*x*u**3/3-d*u**4/12)))
        return (mp.fsum(u*w for u, w in pairs),
                mp.fsum((K*u*u-1)*w for u, w in pairs))

    def gaussian(x):
        alpha = K-1+x*x
        s = 2 / (alpha + mp.sqrt(alpha**2+4*d))
        ds = -2*x*s / (alpha + 2*d*s)
        return x-x**3/3-d*x*s, 1-x*x-d*(s+x*ds)

    x0 = mp.mpf(-1)
    h0 = mp.findroot(lambda h: moments(x0, h)[0], 0)
    height_gap = x0-x0**3/3-sigma*h0-gaussian(x0)[0]
    xf, hf = mp.findroot(moments, (x0, 0))
    xg = mp.findroot(lambda x: gaussian(x)[1], x0)
    af = b*(xf-xf**3/3-sigma*hf) - xf
    ag = b*gaussian(xg)[0] - xg
    return height_gap / d**2, (af-ag) / d**2


def folds():
    print("Frozen curves: [Phi_D(-1)-Phi_G(-1)]/D^2 and [a_f-a_f,G]/D^2")
    limits = -2*(K-3)/(3*K**4), -mp.mpf(1387)/103079215104
    previous = [mp.inf, mp.inf]
    for power in (2, 3, 4, 5):
        d = mp.mpf(10)**(-power)
        coarse, fine = (folded_curves(d, n) for n in (24, 40))
        print(f"  D=1e-{power}", *(mp.nstr(val, 16) for val in fine))
        for j in (0, 1):
            assert abs(coarse[j]-fine[j]) < mp.mpf("1e-23")
            error = abs(fine[j]/limits[j]-1)
            assert error < previous[j] / 8
            previous[j] = error
    print("  limits", *(mp.nstr(val, 16) for val in limits))
    assert max(previous) < mp.mpf("1e-6")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    print("mpmath", mp.__version__, "working decimal digits", mp.mp.dps)
    tables()
    folds()
