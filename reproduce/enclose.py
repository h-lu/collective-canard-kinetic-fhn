"""Rational certificate for the single numerical example at R=3/2.

Uses only the Python standard library.  Appendix B (manuscript/example.tex)
proves the local error bounds and interval composition rule.  See also the
companion note reproduce/CERTIFICATE.md.  All scalar calculations use integers
and fractions.  The enclosure concerns a limiting return coefficient.
"""
from fractions import Fraction as F
from math import isqrt


BITS = 192
GRID = 1 << BITS
ORDER = 52
STEP = F(1, 16)
K = 128
B = F(127, 256)
R = F(3, 2)


def enclose(lower, upper):
    """Round an interval outwards to a fixed dyadic mesh."""
    assert lower <= upper
    return (F((lower * GRID) // 1, GRID),
            F(-((-upper * GRID) // 1), GRID))


def point(value):
    return F(value), F(value)


def add(a, b):
    return enclose(a[0] + b[0], a[1] + b[1])


def subtract(a, b):
    return enclose(a[0] - b[1], a[1] - b[0])


def multiply(a, b):
    products = [u * v for u in a for v in b]
    return enclose(min(products), max(products))


def divide(a, b):
    assert b[0] > 0
    return multiply(a, (1 / b[1], 1 / b[0]))


def polynomial_product(a, b):
    c = [F(0)] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i+j] += u * v
    return c


def taylor_step(center, dx, order):
    """Enclose local U and V, with U(center)=1 and V(center)=0."""
    assert -1 <= center <= R and max(map(abs, dx)) <= STEP
    # Coefficients in ascending powers of z-center.
    A = [K - 2*center + center**2, 2*center - 2, F(1)]
    P = [1 - B*center + B*center**2/3, -B + 2*B*center/3, B/3]
    N = [4 - 2*center, F(-2)]
    M = [B * value for value in A]
    M[0] += 1
    den = polynomial_product(polynomial_product(A, A), P)
    num = polynomial_product(polynomial_product(N, M), A)
    assert den[0] > 0

    U, V = [F(1)], [F(0)]
    for n in range(order):
        # den U' = num U and den V' = N U.
        for solution, rhs in ((U, num), (V, N)):
            known = sum((n-i+1)*den[i]*solution[n-i+1]
                        for i in range(1, min(n+1, len(den))))
            forcing = sum(rhs[i]*U[n-i] for i in range(min(n+1, len(rhs))))
            solution.append((forcing-known) / ((n+1)*den[0]))

    def evaluate(coeff, bound):
        value = point(0)
        for c in reversed(coeff):
            value = add(point(c), multiply(value, dx))
        tail = F(bound, 3 * 4**order)
        return add(value, (-tail, tail))

    return evaluate(U, 16), evaluate(V, F(1, 100))


def advance(endpoint, direction, order):
    """Propagate from zero to a signed endpoint interval."""
    assert direction in (-1, 1)
    c = F(0)
    U, V = point(1), point(0)
    for _ in range(25):
        remaining = subtract(endpoint, point(c))
        done = max(map(abs, remaining)) <= STEP
        dx = remaining if done else point(direction * STEP)
        u, v = taylor_step(c, dx, order)
        V = add(V, multiply(U, v))
        U = multiply(U, u)
        if done:
            return U, V
        c += direction * STEP
    raise ArithmeticError("Unexpected endpoint")


def certify(order=ORDER):
    n = isqrt(5 * GRID**2)
    assert n*n < 5*GRID**2 < (n+1)**2
    sqrt5 = (F(n, GRID), F(n+1, GRID))
    # x here is the voltage offset z, and the left endpoint equals -L.
    left = multiply(point(F(3, 4)), subtract(point(1), sqrt5))
    right = point(R)
    U_l, V_l = advance(left, -1, order)
    U_r, V_r = advance(right, 1, order)
    tau = divide(subtract(multiply(U_l, V_r), multiply(U_r, V_l)),
                 subtract(U_r, U_l))
    beta = (B - F(1, 2))/K + F(1, K**2)
    shift = (1 + 2*B)/8
    chi = (B + F(1, 2))/K**2
    theta0 = 1 / (K * (B*K+1))
    width = multiply(point(shift * chi / beta**2), subtract(point(theta0), tau))
    assert shift/beta == 8160 and beta == F(1, 32768)
    return {"-L": left, "tau": tau, "width": width}


def decimal_interval(interval, digits=28):
    """Outward rounding in base ten, without floating point."""
    scale = 10**digits
    a = (interval[0] * scale) // 1
    b = -((-interval[1] * scale) // 1)

    def display(n):
        sign = "-" if n < 0 else ""
        return f"{sign}{abs(n)//scale}.{abs(n)%scale:0{digits}d}"

    return "[" + display(a) + ", " + display(b) + "]"


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    result = certify()
    finer = certify(ORDER + 8)
    for key, bounds in result.items():
        assert bounds[1] - bounds[0] < F(1, 10**23)
        assert max(bounds[0], finer[key][0]) <= min(bounds[1], finer[key][1])
        print(f"{key:<6s} {decimal_interval(bounds, 22)}")
    for calculation in (result, finer):
        t_low, t_high = calculation["tau"]
        assert F("0.00012009313239545690") < t_low < t_high < F("0.00012009313239545691")
        low, high = calculation["width"]
        assert F("0.0167585455661") < low < high < F("0.0167585455662")
    print("The two rational calculations agree within their enclosures.")

