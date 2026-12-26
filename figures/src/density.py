"""The density which averages the boundary data, on the period cell, for four directions of the normal."""
import sys
import numpy as np
from halfplanes import GOLDEN
from layers import Layer, direction
from model import OFFSET, medium
from style import LINE, SIGNED, plt, save

CASES = [(OFFSET, "close to $e_1$"), (np.arctan(1 / 12), "slope 1/12"), (GOLDEN, "slope 0.618…"), (np.pi / 4 + OFFSET, "close to $(1,1)$")]

if __name__ == "__main__":
    fig, ax = plt.subplots(1, 4, figsize=(13.2, 3.45))
    y = np.meshgrid(np.linspace(0, 1, 300), np.linspace(0, 1, 300))
    for b, (angle, title) in zip(ax, CASES):
        w = Layer(medium, direction(angle)).density(*y)
        print(title, "mean", w[:-1, :-1].mean(), "from", w.min(), "to", w.max())
        im = b.imshow(w, extent=(0, 1, 0, 1), origin="lower", cmap=SIGNED, vmin=-.8, vmax=2.8, interpolation="bilinear")
        b.set(xticks=[], yticks=[])
        for v in b.spines.values():
            v.set_color(LINE)
        b.set_title(title, fontsize=13)
    fig.subplots_adjust(left=.008, right=.925, top=.9, bottom=.02, wspace=.06)
    c = fig.colorbar(im, cax=fig.add_axes([.94, .06, .012, .8]), ticks=[0, 1, 2], boundaries=np.linspace(0, 2.8, 200))
    c.outline.set_visible(False)
    save(fig, sys.argv[1])
