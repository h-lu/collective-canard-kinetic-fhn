"""Regenerate both vector illustrations and their numerical data."""
import argparse
import csv
from pathlib import Path
import os

BASE = Path(__file__).resolve().parents[1]
OUTPUT = BASE / "manuscript" / "figures"
DATA = BASE / "reproduce" / "data"
os.environ.setdefault("MPLCONFIGDIR", str(BASE / "work" / "matplotlib"))
os.environ.setdefault("SOURCE_DATE_EPOCH", "1797652800")

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from limits import R_EXAMPLE, compute, phi, target, THETA_ZERO


mpl.rcParams.update({
    "pdf.fonttype": 42, "ps.fonttype": 42,
    "mathtext.fontset": "stix", "font.family": "STIXGeneral",
    "font.size": 9.5, "axes.labelsize": 10, "axes.linewidth": 0.65,
    "axes.spines.top": False, "axes.spines.right": False,
    "xtick.major.size": 2.5, "ytick.major.size": 2.5,
    "xtick.major.width": 0.6, "ytick.major.width": 0.6,
    "xtick.major.pad": 2, "ytick.major.pad": 2,
    "axes.unicode_minus": True,
    "lines.solid_capstyle": "round",
    "lines.dash_capstyle": "butt",
    "path.simplify": False,
})

INK = "#182734"
GRAY = "#747c83"
PALE = "#abb2b8"
LEFT = "#156391"
MID = "#bb4e12"
VAR = "#00695c"
WIDTH = "#623c90"
DASH = (0, (3, 1.5))


def panels(first_title, second_title):
    fig = plt.figure(figsize=(5.25, 2.18))
    axs = [fig.add_axes([0.085, 0.218, 0.376, 0.635]),
           fig.add_axes([0.59, 0.218, 0.376, 0.635])]
    for ax, title in zip(axs, (first_title, second_title)):
        ax.tick_params(colors=INK)
        ax.spines["left"].set_color(INK)
        ax.spines["bottom"].set_color(INK)
        ax.set_title(title, color=INK, loc="left", fontsize=10.0, pad=8)
    return fig, axs


def arrow(ax, point, vector, color):
    """Center a filled direction arrow at point, tangent in data coordinates."""
    p = ax.transData.transform(point)
    tangent = ax.transData.transform(np.add(point, vector)) - p
    tangent /= np.linalg.norm(tangent)
    tail, head = (ax.transData.inverted().transform(p + k*tangent)
                  for k in (-4.8, 4.8))
    ax.annotate("", xy=head, xytext=tail, annotation_clip=False,
                arrowprops={"arrowstyle": "-|>", "lw": 1.05,
                            "shrinkA": 0, "shrinkB": 0,
                            "color": color, "mutation_scale": 11.3}, zorder=5)


def save_data(name, header, arr):
    DATA.mkdir(parents=True, exist_ok=True)
    with (DATA / (name + ".csv")).open("w", newline="") as out:
        table = csv.writer(out, lineterminator="\n")
        table.writerow(header)
        table.writerows(arr)


def save(fig, name, folder):
    folder.mkdir(parents=True, exist_ok=True)
    fig.savefig(folder / (name + ".pdf"), metadata={
        "Title": name + " — limiting equations of the collective canard",
        "Creator": "reproduce/figures.py"
    })
    plt.close(fig)


def loop(out, z, time, folder):
    fig, (ax, bx) = panels("(a)  Mean trajectory", "(b)  Voltage in slow time")
    R, L = out.radius, out.left
    y = phi(z)-2/3
    ax.set(xlim=(-2.16, 1.22), ylim=(-0.81, 0.81), xlabel=r"Mean voltage $x$",
           xticks=[-2, -1, 0, 1], yticks=[-2/3, 0, 2/3])
    ax.set_yticklabels([r"$-\frac{2}{3}$", "0", r"$\frac{2}{3}$"])
    ax.text(0.125, 0.925, r"$y$", transform=ax.transAxes, color=INK, fontsize=11)
    full = np.linspace(-2.14, 1.21, 501)
    ax.plot(full, full - full**3/3, color=PALE, lw=0.95)
    for mask, color, style in [(z <= 0, LEFT, "-"), (z >= 0, MID, DASH)]:
        ax.plot(z[mask]-1, y[mask], color=color, lw=1.9, ls=style)
    ax.plot([R-1, -L-1], [y[-1]]*2, lw=1.15, color=INK)
    for pos, color in [(-1.70, LEFT), (-0.06, MID)]:
        arrow(ax, (pos, pos-pos**3/3), (1, 1-pos**2), color)
    arrow(ax, (-0.8, y[-1]), (-1, 0), INK)
    ax.plot([-1], [-2/3], marker="o", mfc="white", mec=INK, ms=4.2, zorder=6)
    ax.plot([-L-1, R-1], [y[-1]]*2, "o", color=INK, ms=3, zorder=6)
    ax.text(-1.34, 0.535, "fast return", color=INK, fontsize=9.2)
    ax.text(-1.31, -0.48, "fold", color=INK, fontsize=9.0)
    ax.text(-1.37, -0.04, "slow rise", color=INK, fontsize=9.2)

    bx.set(xlim=(0, 4.42), ylim=(-2.13, 0.77), xticks=[0, 1, 2, 3, 4],
           yticks=[-2, -1, 0, 0.5], xlabel=r"Slow time $\varepsilon t$")
    bx.set_yticklabels(["−2", "−1", "0", "0.5"])
    bx.text(0.03, 0.92, r"$x$", transform=bx.transAxes, color=INK, fontsize=11)
    bx.plot([out.at_fold]*2, [-2.13, -1], ls=":", lw=0.85, color=GRAY)
    for mask, color, style in [(z <= 0, LEFT, "-"), (z >= 0, MID, DASH)]:
        bx.plot(time[mask], z[mask]-1, color=color, lw=1.9, ls=style)
    bx.plot([out.slow_time]*2, [R-1, -L-1], color=INK, lw=1.15)
    bx.plot([out.slow_time]*2, [R-1, -L-1], "o", ms=2.8, color=INK)
    arrow(bx, (out.slow_time, -0.79), (0, -1), INK)
    bx.plot([out.at_fold], [-1], marker="o", mfc="white", mec=INK, ms=4.2, zorder=6)
    bx.text(0.18, -1.04, "attracting", color=LEFT, fontsize=9.3)
    bx.text(1.33, -0.05, "repelling", color=MID, fontsize=9.3)
    bx.text(1.98, -1.60, "fold", color=INK, fontsize=9.0)
    save(fig, "loop", folder)


def variance(out, z, T, folder):
    fig, (ax, bx) = panels("(a)  One slow rise", "(b)  Width coefficient")
    ax.set(xlim=(-1.04, 1.61), ylim=(-2.89, 1.38), xticks=[-1, 0, 1, 1.5],
           yticks=[-2, -1, 0, 1], xlabel=r"Voltage offset $z$")
    ax.set_xticklabels(["−1", "0", "1", "1.5"])
    ax.axvline(0, color=PALE, lw=.85, ls=":")
    ax.plot(z, target(z), lw=1.05, ls=(0, (4, 2)), color=GRAY)
    ax.plot(z, T, lw=1.75, color=VAR)
    ax.plot([-out.left, out.radius], [out.boundary]*2, "o",
            mfc="white", mec=VAR, ms=4, mew=1.15, zorder=4)
    ax.plot([0], [out.incoming], "o", mfc=VAR, mec=VAR, ms=4, zorder=4)
    ax.text(0.24, 0.90, r"$\widehat Q$", fontsize=11, color=GRAY)
    ax.text(0.66, -0.54, r"$\widehat T$", fontsize=11, color=VAR)
    ax.annotate("at fold", xy=(0, out.incoming-0.07), xytext=(0.35, -2.02),
                fontsize=9.1, color=INK, arrowprops={
                    "arrowstyle":"-", "lw":0.75, "color":INK})
    ax.text(-0.70, 0.97, r"$R=3/2$", fontsize=9.2, color=INK)

    radii = np.linspace(0, R_EXAMPLE, 151)
    returns = [compute(radius) for radius in radii[1:]]
    width = np.array([0.] + [item.width for item in returns])
    bx.set(xlim=(0, 1.57), ylim=(0, 0.0188), xticks=[0, .5, 1, 1.5],
           yticks=[0, .005, .010, .015], xlabel=r"Maximum offset $R$")
    bx.set_xticklabels(["0", "0.5", "1", "1.5"])
    bx.set_yticklabels(["0", "0.005", "0.010", "0.015"])
    bx.plot(radii, width, color=WIDTH, lw=1.75)
    bx.plot([R_EXAMPLE], [out.width], marker="o", ms=4, color=WIDTH)
    bx.text(0.11, .0167, r"$\mathcal{C}(R)$", fontsize=10.5, color=WIDTH)
    bx.text(0.56, .01625, "0.01676", fontsize=9.1, color=INK)
    bx.plot([1.13, 1.418], [out.width]*2, lw=.75, ls=":", color=GRAY)
    save(fig, "variance", folder)
    save_data("width", ["R", "L", "tau", "q", "C", "slow_time"],
              [(0, 0, THETA_ZERO, 1, 0, 0)]
              + [(a.radius, a.left, a.tau, a.q, a.width, a.slow_time) for a in returns])


def main():
    global INK, GRAY, PALE, LEFT, MID, VAR, WIDTH
    parser = argparse.ArgumentParser()
    parser.add_argument("--mono", action="store_true")
    args = parser.parse_args()
    folder = OUTPUT
    if args.mono:
        INK, GRAY, PALE = "#222222", "#666666", "#aaaaaa"
        LEFT, MID, VAR, WIDTH = "#333333", "#666666", "#222222", "#222222"
        folder = BASE / "work" / "mono"
    out = compute(R_EXAMPLE)
    z = np.r_[np.linspace(-out.left, 0, 225), np.linspace(0, out.radius, 345)[1:]]
    T, time = out.evaluate(z)
    assert np.all(np.diff(time) > 0)
    assert abs(phi(z[0]) - phi(z[-1])) < 1e-14
    assert abs(T[0] - T[-1]) < 1e-12
    loop(out, z, time, folder)
    variance(out, z, T, folder)
    save_data("rise", ["z", "x", "y", "slow_time", "Qhat", "That"],
              zip(z, z-1, phi(z)-2/3, time, target(z), T))


if __name__ == "__main__":
    main()

