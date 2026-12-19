"""Limiting geometry and scalar variance return at zero diffusivity."""
from dataclasses import dataclass
import numpy as np
from scipy.integrate import solve_ivp


K = 128
b = 127 / 256
R_EXAMPLE = 1.5
BETA = (b - 0.5) / K + 1 / K**2
LAMBDA_C = (1 + 2 * b) / 8
CHI = (b + 0.5) / K**2
THETA_ZERO = 1 / (K * (b * K + 1))
SCALE = b * K**3 / 2


def left(radius):
    """Positive left distance. Use the rationalized quadratic formula."""
    return (2 * radius * (3 - radius) /
            (3 - radius + np.sqrt(3 * (3 - radius) * (1 + radius))))


def phi(z):
    return z**2 * (1 - z / 3)


def velocity(z):
    return (1 - b * z + b * z**2 / 3) / (2 - z)


def rate(z):
    return 2 * (b + 1 / (K - 2 * z + z**2)) / velocity(z)


def target(z):
    """Scaled difference (b K^3/2)(Theta(z)-Theta(0)), without cancellation."""
    j = z * (2 - z)
    alpha = K - j
    return SCALE * j * (2 * b * K + 1 - b * j) / (
        alpha * (b * alpha + 1) * K * (b * K + 1)
    )


@dataclass(frozen=True)
class Return:
    radius: float
    left: float
    q: float
    incoming: float
    boundary: float
    slow_time: float
    at_fold: float
    flow: object

    @property
    def tau(self):
        return THETA_ZERO + self.incoming / SCALE

    @property
    def width(self):
        """Limit of (D_c - D_eps(R))/eps^2 at a=a_0."""
        return -LAMBDA_C * CHI * self.incoming / (BETA**2 * SCALE)

    def evaluate(self, z):
        integral, source, elapsed = self.flow(z)
        return self.boundary * np.exp(-integral) + source, elapsed


def compute(radius, rtol=5e-13, atol=2e-15):
    """Affine propagation with zero initial particular solution on the rise."""
    if not 0 < radius < 2:
        raise ValueError("Require 0 < R < 2.")
    length = left(radius)

    def ode(z, y):
        return rate(z), rate(z) * (target(z) - y[1]), 1 / velocity(z)

    sol = solve_ivp(ode, (-length, radius), [0., 0., 0.], method="DOP853",
                    rtol=rtol, atol=atol, dense_output=True)
    if not sol.success:
        raise RuntimeError(sol.message)
    integral, particular, duration = sol.y[:, -1]
    boundary = particular / (-np.expm1(-integral))
    j0, y0, fold_time = sol.sol(0.)
    incoming = np.exp(-j0) * boundary + y0
    return Return(radius, length, np.exp(-integral), incoming, boundary,
                  duration, fold_time, sol.sol)


if __name__ == "__main__":
    for R in (0.05, 0.25, 0.5, 1., 1.5):
        out = compute(R)
        print("R", R, "tau", out.tau, "width", out.width,
              "W(0)", out.incoming, "Wb", out.boundary,
              "slow time", out.slow_time, "fold", out.at_fold, "q", out.q)
    print("targets", target(-left(R_EXAMPLE)), target(1), target(R_EXAMPLE))

