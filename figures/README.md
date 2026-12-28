# Figures

[Overview](../README.md)

The pictures and films on the first page and in the [guide](../story) are computed by the programs in [`src/`](src). They illustrate the theorems. They are not part of the proofs.

**The running example** ([`model.py`](src/model.py)). The scalar equation in the plane with the coefficient $a(y)=e^{\cos2\pi y_1+\cos2\pi y_2}$ and the boundary values $g(y)=\sin2\pi y_1+\sin2\pi y_2+\sin2\pi(y_1+y_2)$. The homogenized matrix of this coefficient is the identity.

**The layers** ([`layers.py`](src/layers.py)). Write a layer as a function of the point $y=\theta-tn$ in place of $\theta$, with the notation of [Step 1](../story/1-torus.md). In these variables the coefficient does not depend on the distance to the boundary. The computation keeps finitely many frequencies, those with components of absolute value at most 6. Then a layer is a superposition of exponentials, which are found from an eigenvalue problem for a matrix. For rational directions the exponentials do not all decay. Therefore the directions in the programs for the films, the half-planes, the homogenized data and `depth.svg` are rotated by about $1.4\cdot10^{-7}$ radians.

In the film of the half-plane which turns, the point on the right is the value at infinite distance. Near a simple lattice direction the layer is much longer than the strip on the left, and the color at the top of the strip can still be different.

**The disk** ([`disk.py`](src/disk.py)). The equation in the unit disk is solved with finite volumes in polar coordinates, with 16 cells on the length $\varepsilon$ in the direction of the radius, and a similar resolution along the circles. The limit is the harmonic function whose boundary values are the homogenized data, computed from the layers for 1024 directions.

**The expansion** ([`expansion.py`](src/expansion.py)). For the picture `layer.png` the coefficients are constant, $A=I$, and the boundary values on the unit circle are $a(p) e^{2\pi iy_1}$ with $a=1+0.3\cos\varphi+0.2\sin2\varphi$ at the angle $\varphi$. Then the equations for the layers are ordinary differential equations in $t$, and the other terms are harmonic functions in the disk, which are computed with the fast Fourier transform.

**The cones** ([`cones.py`](src/cones.py)). The coefficients are $A=(1+\eta a)I$, where $a$ has the Fourier coefficients $a_0=0$ and $a_k=e^{-0.4\vert k\vert}$ for $k\neq0$, and $\eta\max\vert a\vert=0.45$. The boundary values are $g(x,y)=V\cdot(\nabla a(y)+cx)$ with a fixed unit vector $V$: it is proportional to $(\sqrt5,\sqrt3,\sqrt2)$ for $d=3$, and to $(\sqrt3,\sqrt2)$ for $d=2$. This is the example of the theorem on kinks at every rational normal, plus the term $cV\cdot x$. That term does not oscillate. It adds a smooth function to the homogenized data, and the number $c$ is chosen such that they are orthogonal to the linear functions; otherwise one would only see a linear function in the picture. The theorem says that there is a cone at every rational direction for all but countably many $\eta$. It does not say this for the number $\eta$ of the pictures.

The computation keeps the frequencies $\vert k\vert\leq9$ for $d=3$, which are 3071, and $\vert k\vert\leq14$ for $d=2$. The map from the boundary values to the fluxes solves a matrix Riccati equation. The slopes of the cones are computed in two ways, from difference quotients of the computed function and from the cone formula. The difference is less than 0.3 percent for the step $10^{-4}$, and it is proportional to the step. In `decomposition.svg` the cones are subtracted with the slopes from the formula, and nothing is fitted. A cone is cut off smoothly at an angle of $40^\circ/\sqrt{\vert k\vert}$ from its vertex. The program [`check_cones.py`](src/check_cones.py) repeats the comparisons.

In the pictures of the sphere the radius is $1+0.3 \bar g/\max\vert\bar g\vert$. The surface has 1.1 million points, with circles around the rational directions with $\vert k\vert\leq7$, and is drawn with Blender. The bright colors are compressed, so the colors are not a quantitative scale.

In `two-layers.png` the coefficient is that of the running example, whose homogenized matrix is the identity.

| Picture | Program | |
|---|---|---|
| `sphere.webp`, `sphere.png` | [`sphere.py`](src/sphere.py), [`sphere_blender.py`](src/sphere_blender.py) | homogenized data on the sphere, as a relief |
| `decomposition.svg` | [`decomposition.py`](src/decomposition.py) | a smooth function plus cones |
| `two-layers.png` | [`two_layers.py`](src/two_layers.py) | why a rational direction makes a cone |
| `spaces.svg` | [`spaces.py`](src/spaces.py) | the spaces to which the data belong |
| `convergence.gif` | [`convergence.py`](src/convergence.py) | the solution in the disk and its limit |
| `halfplanes.png` | [`halfplanes.py`](src/halfplanes.py) | four half-planes |
| `turning.gif` | [`turning.py`](src/turning.py) | a half-plane which turns |
| `data.svg` | [`data.py`](src/data.py) | the homogenized data and their slope |
| `torus.png` | [`torus.py`](src/torus.py) | boundary lines on the period cell |
| `density.png` | [`density.py`](src/density.py) | the density of the homogenized data |
| `depth.svg` | [`depth.py`](src/depth.py) | the gradient of the layer as a function of the distance |
| `two-normals.png` | [`two_normals.py`](src/two_normals.py) | two half-planes in one medium |
| `flares.png` | [`flares.py`](src/flares.py) | the difference between the solution and its limit |
| `cover.png` | [`cover.py`](src/cover.py) | an illustration of the cover of the boundary |
| `layer.png` | [`layer.py`](src/layer.py) | the gradient in the layer and the error of the expansion |
| `proof-map.svg` | [`tikz/proof-map.tex`](src/tikz/proof-map.tex) | drawn with TikZ |

The programs need Python with numpy, scipy, matplotlib and Pillow, and Blender 4 for the sphere. On a machine with many cores the first two films need some minutes, the data on the sphere about 15 minutes, and the film of the sphere about 20 minutes. The proof map needs LaTeX and dvisvgm. Computed data are kept in `src/cache`; delete this folder if you change a program. The environment variable `WORKERS` limits the number of processes.

```bash
cd src
for p in halfplanes torus density cover flares layer; do python3 $p.py ../$p.png; done
for p in data depth; do python3 $p.py ../$p.svg; done
python3 two_normals.py ../two-normals.png
python3 turning.py ../turning.gif
python3 convergence.py ../convergence.gif
for p in sphere two_layers; do python3 $p.py ../${p/_/-}.png; done
python3 sphere.py ../sphere.webp
for p in decomposition spaces; do python3 $p.py ../$p.svg; done
cd tikz && pdflatex proof-map.tex && dvisvgm --pdf --no-fonts -o ../../proof-map.svg proof-map.pdf
```
