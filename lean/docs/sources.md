# Sources

[Lean formalization](../README.md)

The code and the documentation cite these texts by the keys below. `AKMP L254` means line 254 of the named TeX file in the arXiv
source package of the named version. The package is available from `https://arxiv.org/src/` followed by the identifier with its
version, and `sha256` is its checksum. The documentation, the main statements and their definitions cite the printed numbers of
the same versions instead. `PROOF §6.4` is Section 6.4 of [proof.md](proof.md), and `NOTE §4` is
Section 4 of [the note](../../paper/homogenized-boundary-data.pdf).

| Key | Paper | arXiv | TeX file | sha256 of the package |
|---|---|---|---|---|
| AKMP | S. Armstrong, T. Kuusi, J.-C. Mourrat, C. Prange, *Quantitative analysis of boundary layers in periodic homogenization* | [1607.06716v2](https://arxiv.org/abs/1607.06716v2) | `boundarylayers.tex` | `2a8dcaed41a839fbccaf8f84b91690914f17ede93a8a6ea216d6fbe0b9e80dd6` |
| SZ16 | Z. Shen, J. Zhuge, *Boundary layers in periodic homogenization of Neumann problems* | [1610.05273v2](https://arxiv.org/abs/1610.05273v2) | `Shen-Zhuge-2.tex` | `818cc66f35c902d7caab76253439222e0ae849197859fd12938315084af89323` |
| SZ17 | Z. Shen, J. Zhuge, *Regularity of homogenized boundary data in periodic homogenization of elliptic systems* | [1707.03160v1](https://arxiv.org/abs/1707.03160v1) | `Shen-Zhuge-4.tex` | `53e0e4c934c8dda34427169443ebdd95b2d5794c8902de354989e7c3d51c1867` |
| NOTE | [*Homogenized boundary data are Lipschitz*](../../paper/homogenized-boundary-data.pdf), the fourth paper, in this repository | – | [`homogenized-boundary-data.tex`](../../paper/homogenized-boundary-data.tex) | – |
| Expansion paper | [*Boundary layers to all orders in periodic homogenization*](../../paper/boundary-layers-to-all-orders.pdf), the fifth paper, in this repository | – | [`boundary-layers-to-all-orders.tex`](../../paper/boundary-layers-to-all-orders.tex) | – |
| Structure paper | [*The structure of homogenized boundary data*](../../paper/homogenized-boundary-data-structure.pdf), the sixth paper, in this repository | – | [`homogenized-boundary-data-structure.tex`](../../paper/homogenized-boundary-data-structure.tex) | – |
| SLN | Z. Shen, *Lectures on periodic homogenization of elliptic systems* | [1710.11257v1](https://arxiv.org/abs/1710.11257v1) | `Homogenization-1.tex` | `48a4e0438856cf5a4f14c202724f94c2122e557b7ad12c1bb7a0b4ff8dfd5f65` |
| KLS | C. Kenig, F. Lin, Z. Shen, *Periodic homogenization of Green and Neumann functions* | [1201.1440v1](https://arxiv.org/abs/1201.1440v1) | `kls3.tex` | `1e0e3ba83ac1043dda1a8aa19571d03a2d55ee16a56a422119131f23ade8fe7a` |
| PRA | C. Prange, *Asymptotic analysis of boundary layer correctors in periodic homogenization* | [1205.1472v1](https://arxiv.org/abs/1205.1472v1) | `Prange_BLtail.tex` | `3fc1da038d5404717ad62b5de3c0d51a5b5fc59e4b0221618c2c830961bbafdc` |

AKMP, SZ16 and SZ17 are the sources of eleven of the main statements, including their consequences and the combined rates with the additional planar centered Neumann result. The proofs use ideas from SLN, KLS and PRA for background results. The statements `Lipschitz.Dirichlet`, `Lipschitz.Neumann` and `Lipschitz.Sharp` are from the note [Homogenized boundary data are Lipschitz](../../paper/homogenized-boundary-data.pdf). The statements in the namespace `Expansion` are from the paper [Boundary layers to all orders in periodic homogenization](../../paper/boundary-layers-to-all-orders.pdf). The statements in the namespaces `Structure`, `Regularity`, `PointExpansion`, `ConeFormula`, `ConeData`, `ConeTrace` and `Laminate` and the statements `SymbolScalar` and `KinksEverywhere` are from the paper [The structure of homogenized boundary data](../../paper/homogenized-boundary-data-structure.pdf).
