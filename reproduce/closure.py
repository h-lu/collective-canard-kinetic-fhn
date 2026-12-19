"""Check the formal comparison in Section 9.5 with exact rational arithmetic.

This tests coefficients, including the change in the reference equation
when only its frozen curve is replaced. No periodic solutions are computed.
"""
from fractions import Fraction as F

K = F(128)
b = F(127, 256)


def frozen_gap(x):
    """Return the D^2 coefficient of Phi_D(x) - Phi_G(x) at fixed x."""
    alpha = K - 1 + x*x
    # Even moments of the centered normal distribution at sigma=0.
    m2 = 1 / alpha
    m4 = 3 * m2 / alpha
    m6 = 5 * m4 / alpha
    # Linear coefficients in sigma for the tilt and the centered third moment.
    tilt = x * m4 / (3 * m2)
    m3_linear = tilt * m4 - x * m6 / 3
    assert m3_linear == -2 * x / alpha**3
    # Linear coefficients in D from pi L(u^2) = 0 and (alpha + D s_G)s_G = 1.
    variance = -(x * m3_linear + m4 / 3) / alpha
    gaussian = -m2**2 / alpha
    gap = -x * (variance - gaussian) - m3_linear / 3
    assert gap == 2*x * (alpha - 3*x*x) / (3 * alpha**4)
    return gap


def check():
    # At z=0 the leading slow speed is B_0 and g_0 = 1/(K-2z+z^2).
    speed = F(1, 2)
    speed_prime = (1 - 2*b) / 4
    g, gp, gpp = 1 / K, 2 / K**2, -2 / K**2 + 8 / K**3
    coefficient = ((b + 2*g)*gp - speed*gpp) / 2
    planar = speed * (speed_prime + b)
    assert coefficient == (b + F(1, 2)) / K**2
    assert planar == (1 + 2*b) / 8
    # Perturb the minimum of f(x) by -D*x/alpha, with f''(-1)=2.
    x_slope = (1 / K - 2 / K**2) / 2
    beta = b / K - x_slope
    assert beta == F(1, 32768) and planar / beta == 8160
    for x in (F(-3, 2), F(0), F(1, 2)):
        frozen_gap(x)

    # H_2(x) = 2x/(3 alpha^3) - 2x^3/alpha^4.
    h = frozen_gap(F(-1))
    dh = F(2, 3) / K**3 - 10 / K**4 + 16 / K**5
    fold_gap = b*h + dh / 2
    reference_gap = -fold_gap * (planar / beta)**2 / beta
    assert fold_gap == F(-1387, 103079215104)
    assert reference_gap == F(30063225, 1024)
    print("beta =", beta, "  chi_0 =", coefficient, "  lambda_c/beta =", planar/beta)
    print("D^2 coefficient of a_f - a_f,G =", fold_gap)
    print("epsilon^2 coefficient for the reference root (original - modified) =",
          reference_gap)
    print("Only a_f is replaced on the left of the reference equation.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    check()
