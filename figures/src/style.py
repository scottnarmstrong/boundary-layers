import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap

INK, SOFT, LINE, BLUE, ORANGE = "#191919", "#666666", "#b9bec7", "#257de0", "#f47230"
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 12, "svg.fonttype": "path", "svg.hashsalt": "boundary-layers", "mathtext.fontset": "cm",
                     "axes.edgecolor": LINE, "xtick.color": SOFT, "ytick.color": SOFT, "axes.labelcolor": INK, "text.color": INK})
# negative values blue, positive values orange
SIGNED = LinearSegmentedColormap.from_list("signed", [(0, "#0b2f5c"), (.2, BLUE), (.38, "#a9cdf5"), (.5, "#fbfaf8"), (.62, "#fbc6a6"),
                                                      (.8, ORANGE), (1, "#7a2a08")])


def bare(ax):
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)


def save(fig, name):
    fig.savefig(name, dpi=120, facecolor="white", metadata={"Date": None} if name.endswith("svg") else None)


def gif(frames, name, durations):
    """Write RGB images as an animation, with one palette: the signed colors, grays, and the colors of the lines."""
    import numpy as np
    from PIL import Image
    from scipy.spatial import cKDTree
    colors = [tuple(int(round(255 * c)) for c in SIGNED(i / 199)[:3]) for i in range(200)]
    colors += [(g, g, g) for g in np.linspace(25, 255, 40).astype(int).tolist()]
    for c in (BLUE, ORANGE):
        rgb = np.array([int(c[i:i + 2], 16) for i in (1, 3, 5)])
        colors += [tuple(int(v) for v in 255 - (255 - rgb) * s) for s in np.linspace(.15, 1, 8)]
    tree, out = cKDTree(colors), []
    for f in frames:
        rgb = np.asarray(f.convert("RGB")).astype(np.int64)
        found, where = np.unique(rgb @ (65536, 256, 1), return_inverse=True)
        nearest = tree.query(np.c_[found >> 16, found >> 8 & 255, found & 255])[1].astype(np.uint8)
        out.append(Image.fromarray(nearest[where].reshape(rgb.shape[:2]), "P"))
        out[-1].putpalette([v for c in colors for v in c])
    out[0].save(name, save_all=True, append_images=out[1:], duration=durations, loop=0, optimize=False)
