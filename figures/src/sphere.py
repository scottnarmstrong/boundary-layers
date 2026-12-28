"""The homogenized Dirichlet datum on the unit sphere as a relief, for the example of cones.py in dimension three.

A = (1 + eta a) I and g(x, y) = V . (grad a(y) + SHIFT x). The second term of g does not oscillate, and it adds the smooth function
SHIFT V . n to the homogenized datum. The number SHIFT is chosen such that the datum is orthogonal to the linear functions.

The datum is V . (SHIFT n - G(n)) with a vector G(n) that has the symmetries of the cube. So it suffices to compute G in the triangle
n_1 >= n_2 >= n_3 >= 0, which is 1/48 of the sphere. Write G = eta F + C, where F is the first variation at eta = 0, an explicit
sum over the frequencies. The difference C is much smaller. It is computed from the linear system with the frequencies |k| <= R at
the nodes of a grid in the triangle. The sum F contains the frequencies |k| <= R_FIRST. Between the nodes C - PART eta F - c n is
interpolated linearly. The number PART is chosen such that the cones of this function are small, and c such that its linear part is.

    python3 sphere.py ../sphere.png            the picture
    python3 sphere.py ../sphere.webp           the turning sphere"""
import json
import os
import subprocess
import sys
import tempfile
from multiprocessing import Pool
import numpy as np
from PIL import Image
from scipy.spatial import ConvexHull, cKDTree
from cones import Example, unit
from model import cached, workers
from style import INK, SIGNED, plt

DECAY, R, R_FIRST = .4, 9, 20
V = np.sqrt([5., 3, 2]) / np.sqrt(10)
GRID = 24                                              # subdivisions of the edges of the triangle
PART = .022
RELIEF = .3                                            # radius 1 + RELIEF gbar / max|gbar|
OFF = 1e-7 * np.array([.3, .55, -.77])                 # keeps the computed directions off the rational ones
CORNERS = np.array([[1, 0, 0], [1, 1, 0], [1, 1, 1]]) / np.sqrt([[1], [2], [3]])


# --- the datum

def difference(n):
    """C at the normal n."""
    e = Example(R, 3, DECAY)
    n = unit(n + OFF)
    return e.datum(n) - e.eta * e.first_variation(n)


def nodes():
    i, j = np.meshgrid(np.arange(GRID + 1), np.arange(GRID + 1), indexing="ij")
    keep = i + j <= GRID
    return i[keep], j[keep], unit(np.c_[GRID - i[keep] - j[keep], i[keep], j[keep]] @ CORNERS / GRID)


def table():
    """C at the nodes, as an array with the indices (i, j)."""
    i, j, n = nodes()
    with Pool(workers(14)) as p:
        c = np.array(p.map(difference, n, chunksize=1))
    out = np.full((GRID + 2, GRID + 2, 3), np.nan)
    out[i, j] = c
    return out


def interpolate(tab, n):
    """C at the normals n: they are moved to the triangle by a symmetry of the cube, and the vector C is moved back."""
    order = np.argsort(-np.abs(n), axis=1, kind="stable")
    m = np.take_along_axis(np.abs(n), order, 1)
    b = np.c_[m[:, 0] - m[:, 1], (m[:, 1] - m[:, 2]) * np.sqrt(2), m[:, 2] * np.sqrt(3)]     # coordinates in the basis CORNERS
    b *= GRID / b.sum(1, keepdims=True)
    x, y = b[:, 1], b[:, 2]
    i, j = np.floor(x + 1e-12).astype(int), np.floor(y + 1e-12).astype(int)
    x, y = x - i, y - j
    up = x + y > 1 + 1e-9
    a = np.where(up[:, None], tab[i + up, j + up], tab[i, j])
    p, q = tab[i + 1, j], tab[i, j + 1]
    s, t = np.where(up, 1 - y, x), np.where(up, 1 - x, y)
    w = 1 - s - t
    c = np.zeros_like(n)
    for coefficient, value in ((w, a), (s, p), (t, q)):
        c += np.where(np.abs(coefficient[:, None]) < 1e-9, 0, coefficient[:, None] * np.nan_to_num(value))
    out = np.empty_like(c)
    np.put_along_axis(out, order, c, 1)
    return out * np.where(n < 0, -1, 1)


def first(n):
    """eta F(n)."""
    e = first.example
    return np.vstack([e.eta * e.first_variation(q) for q in np.array_split(n, max(1, len(n) // 200))])


def start():
    first.example = Example(R_FIRST, 3, DECAY, matrices=False)


def fibonacci(n):
    i = np.arange(n) + .5
    z, phi = 1 - 2 * i / n, np.pi * (1 + 5**.5) * i
    r = np.sqrt(1 - z * z)
    return np.c_[r * np.cos(phi), r * np.sin(phi), z]


def first_variation(n):
    """eta F(n) at many normals."""
    with Pool(workers(14), start) as p:
        return np.vstack(p.map(first, np.array_split(n, max(1, len(n) // 8000))))


def vector(n):
    """G(n) at many normals."""
    i, j, corners = nodes()
    tab = cached("sphere-difference", table).copy()
    tab[i, j] -= PART * first_variation(unit(corners + OFF))
    c = (tab[i, j] * corners).sum(1).mean()
    tab[i, j] -= c * corners
    return (1 + PART) * first_variation(n) + interpolate(tab, n) + c * n


def shift():
    """The number SHIFT."""
    n = fibonacci(20000)
    return float((vector(n) * n).sum(1).mean())


# --- the surface

def directions(height):
    """The rational directions of height at most `height`."""
    r = np.arange(-height, height + 1)
    k = np.stack(np.meshgrid(r, r, r, indexing="ij"), -1).reshape(-1, 3)
    q = (k**2).sum(1)
    k = k[(q > 0) & (q <= height**2) & (np.gcd.reduce(k, axis=1) == 1)]
    return unit(k.astype(float))


def points(spacing, height):
    """Points on the sphere: evenly distributed, with circles around the rational directions of small height."""
    p, nu = fibonacci(int(4 * np.pi / (.866 * spacing**2))), directions(height)
    tree = cKDTree(nu)
    radius = np.minimum(.035, .45 * tree.query(nu, k=2)[0][:, 1])
    dist, i = tree.query(p)
    out = [p[dist > radius[i]], nu]
    turn = np.arange(36) * 2 * np.pi / 36
    for v, r in zip(nu, radius):
        a = unit(np.cross(v, (.123, .456, .789)))
        b = np.cross(v, a)
        for j, q in enumerate(np.geomspace(4e-4, .96 * r, max(4, int(np.log(r / 4e-4) / np.log(1.35))))):
            t = turn + np.pi / 36 * (j % 2)
            out.append(np.sqrt(1 - q * q) * v + q * (np.cos(t)[:, None] * a + np.sin(t)[:, None] * b))
    return unit(np.vstack(out))


def triangles(p):
    f = ConvexHull(p).simplices
    inward = np.einsum("ij,ij->i", np.cross(p[f[:, 1]] - p[f[:, 0]], p[f[:, 2]] - p[f[:, 0]]), p[f[:, 0]]) < 0
    f[inward] = f[inward][:, ::-1]
    return f


def write_ply(name, p, f, rgb):
    """The surface with vertex colors. The colors are converted from sRGB to linear values."""
    rgb = np.where(rgb <= .04045, rgb / 12.92, ((rgb + .055) / 1.055)**2.4)
    head = ["ply", "format binary_little_endian 1.0", f"element vertex {len(p)}"]
    head += [f"property float {q}" for q in ("x", "y", "z", "red", "green", "blue", "alpha")]
    head += [f"element face {len(f)}", "property list uchar int vertex_indices", "end_header"]
    faces = np.empty(len(f), dtype=[("n", "u1"), ("v", "<i4", 3)])
    faces["n"], faces["v"] = 3, f
    with open(name, "wb") as o:
        o.write(("\n".join(head) + "\n").encode())
        o.write(np.c_[p, rgb, np.ones(len(p))].astype("<f4").tobytes())
        o.write(faces.tobytes())


# --- the pictures

FRONT = (.19, .98, .42)                                # the direction from which one looks
LOOK = dict(ambient=.45, lights=[(1.2, 4.6, 1.9, 235, .7), (0, -3.2, 3, 66, 5)], roughness=.5, specular=.12)


def frame(front, up=(0, 0, 1)):
    front = unit(np.array(front, float))
    right = unit(np.cross(up, front))
    return np.array([right, np.cross(front, right), front])


def surface():
    """The points of the relief, the triangles, and the values gbar / max|gbar|."""
    p = cached("sphere-points", lambda: points(.0045, 7))
    f = cached("sphere-triangles", lambda: triangles(p))
    q = cached("sphere-values", lambda: vector(p))
    s = float(cached("sphere-shift", lambda: np.array(shift())))
    value = (s * p - q) @ V
    top = np.abs(value).max()
    surface.top = top
    print("points", len(p), "SHIFT", round(s, 5), "max |gbar|", round(top, 6))
    return p * (1 + RELIEF * value / top)[:, None], f, value / top


def colors(value):
    """Blue for negative and orange for positive values; the power makes small values more visible."""
    return SIGNED(.5 + .5 * np.sign(value) * np.abs(value)**.7)[:, :3]


def render(p, f, value, threads=16, **settings):
    """Run Blender. The frames are files in the folder settings["folder"]."""
    here = os.path.dirname(os.path.abspath(__file__))
    folder = settings["folder"]
    write_ply(os.path.join(folder, "mesh.ply"), p, f, colors(value))
    with open(os.path.join(folder, "settings.json"), "w") as o:
        json.dump({**LOOK, **settings}, o)
    done = subprocess.run(["blender", "-b", "-t", str(workers(threads)), "-P", os.path.join(here, "sphere_blender.py"), "--",
                           os.path.join(folder, "mesh.ply"), os.path.join(folder, "settings.json")], capture_output=True, text=True)
    if "Saved" not in done.stdout:
        raise RuntimeError(done.stdout + done.stderr)


def develop(name, size, knee=.55, white=.94):
    """The rendered picture as an array of sRGB values and transparency between 0 and 1. The luminance is not changed below `knee`,
    and it is compressed above it, such that it stays below `white`."""
    im = np.fromfile(name, "<f4").reshape(size[1], size[0], 4)[::-1].astype(float)
    alpha = np.clip(im[..., 3:], 0, 1)
    rgb = im[..., :3] / np.maximum(alpha, 1e-4)
    y = np.maximum(rgb @ (.2126, .7152, .0722), 1e-6)[..., None]
    room = white - knee
    rgb *= np.where(y > knee, knee + room * (1 - np.exp(-(np.maximum(y, knee) - knee) / room)), y) / y
    rgb *= np.minimum(1, .99 / np.maximum(rgb.max(-1, keepdims=True), 1e-6))      # keeps the hue of very bright colors
    return np.concatenate([np.where(rgb <= .0031308, 12.92 * rgb, 1.055 * np.maximum(rgb, 1e-9)**(1 / 2.4) - .055), alpha], -1)


def rendered(size, samples, width, middle, angles, **settings):
    """The pictures of the relief, turned by the angles about the third axis (with the values between 0 and 255), and its points."""
    p, f, value = surface()
    with tempfile.TemporaryDirectory() as folder:
        names = [os.path.join(folder, "frame%03d" % i) for i in range(len(angles))]
        render(p, f, value, folder=folder, size=size, samples=samples, frame=frame(FRONT).tolist(), width=width, middle=middle,
               frames=list(zip(names, angles)), **settings)
        return [(255 * develop(q, size) + .5).astype(np.uint8) for q in names], p


# the labelled directions, and the positions of the labels relative to the peaks, in units of the radius
LABELS = {(1, 0, 0): (.23, 0), (0, 1, 0): (0, -.09), (0, 0, 1): (0, -.15), (1, 1, 0): (.05, -.08), (1, 0, 1): (.15, -.03), (0, 1, 1): (.13, 0),
          (1, 1, 1): (0, .065), (1, 2, 0): (0, -.07), (2, 1, 1): (0, .05), (1, 2, 1): (0, .05), (1, 1, 2): (0, .05)}


def picture(name, size=(1800, 1400), width=2.95, middle=(-.08, .06), samples=1024):
    (im,), p = rendered(size, samples, width, middle, [0])
    h = width * size[1] / size[0]
    box = (middle[0] - width / 2, middle[0] + width / 2, middle[1] - h / 2, middle[1] + h / 2)
    fig = plt.figure(figsize=(size[0] / 200, size[1] / 200))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.imshow(im, extent=box, interpolation="none")
    find = cKDTree(unit(p))
    for k, (dx, dy) in LABELS.items():
        x, y = frame(FRONT)[:2] @ p[find.query(unit(np.array(k, float)))[1]]
        ax.text(x + dx, y + dy, "(%d, %d, %d)" % k, ha="center", va="center", fontsize=12 if sum(k) < 4 else 10.5, color=INK)
    ax.set(xlim=box[:2], ylim=box[2:])
    ax.axis("off")
    fig.savefig(name, dpi=200, transparent=True, pil_kwargs={"optimize": True})


def film(name, size=(720, 640), width=2.7, middle=(0, .02), samples=96, frames=144):
    """One turn, with 18 frames in a second, as an animated WebP picture with a transparent background."""
    ims, _ = rendered(size, samples, width, middle, [-360 * i / frames for i in range(frames)])
    ims = [Image.fromarray(im, "RGBA") for im in ims]
    ims[0].save(name, save_all=True, append_images=ims[1:], duration=round(1000 / 18), loop=0, quality=93, method=4, minimize_size=False)


if __name__ == "__main__":
    (film if sys.argv[1].endswith("webp") else picture)(sys.argv[1])
