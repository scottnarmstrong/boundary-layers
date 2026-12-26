# Lean formalization

[Overview](../README.md) · [The main theorems](docs/theorems.md) · [Correspondence with the papers](docs/correspondence.md) · [Differences from the papers](docs/differences.md) · [Proof](docs/proof.md) · [Sources](docs/sources.md)

A Lean 4 and Mathlib formalization of the main theorems of four papers:

> **[AKMP]** S. Armstrong, T. Kuusi, J.-C. Mourrat and C. Prange, *Quantitative analysis of boundary layers in periodic
> homogenization*, Arch. Ration. Mech. Anal. (2017), [arXiv:1607.06716v2](https://arxiv.org/abs/1607.06716v2).
>
> **[SZ16]** Z. Shen and J. Zhuge, *Boundary layers in periodic homogenization of Neumann problems*, Comm. Pure Appl.
> Math. (2018), [arXiv:1610.05273v2](https://arxiv.org/abs/1610.05273v2).
>
> **[SZ17]** Z. Shen and J. Zhuge, *Regularity of homogenized boundary data in periodic homogenization of elliptic
> systems*, J. Eur. Math. Soc. (2020), [arXiv:1707.03160v1](https://arxiv.org/abs/1707.03160v1).
>
> **[Note]** *Homogenized boundary data are Lipschitz* (2026), [PDF](../paper/homogenized-boundary-data.pdf) in this repository.

The library has about 148,000 lines in 603 files, including comments and blank lines. It contains no `sorry` and uses only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Mathlib is the sole direct package dependency. The background results are proved here.

## Main results

All theorems are proved with no hypothesis beyond those of the statement, for every dimension $`d`$ in the range shown
and, except for the example, for every system size. Here $`\sigma>0`$ is arbitrarily small, and the constants do not depend on $`\varepsilon`$. The rate
theorems include the existence of the correctors and of the homogenized data, and unique solvability of both problems.

| In the papers | Statement | Proof |
|---|---|---|
| **[AKMP], Theorem 1.** Homogenization of the Dirichlet problem, $`d\ge2`$: $`\Vert u_\varepsilon-u_0\Vert_{L^q}^q\le C\varepsilon^{\beta-\sigma}`$ for $`2\le q\lt\infty`$, with $`\beta=\frac13,\frac23,1`$ for $`d=2`$, $`d=3`$, $`d\ge4`$, and $`\bar g\in W^{s,1}`$ for $`0\lt s\lt2/3`$ in $`d=2`$, with weak $`L^{2(d-1)/3}`$ tangential gradient in $`d\ge3`$ | [`AKMP.Theorem11.Stmt`](BoundaryLayers/Statements/Main/AKMP.lean#L26) | [`AKMP.Theorem11.proof`](BoundaryLayers/Proofs/Main/Rates/Assembly.lean#L42) |
| **[SZ16], Theorem 1.2.** Dirichlet problem, $`d\ge2`$: $`L^2`$ rates $`\varepsilon^{1/4-\sigma}`$ for $`d=2`$ and $`\varepsilon^{1/2-\sigma}`$ for $`d=3`$; $`\bar g\in W^{1,q}`$ for $`1\le q\lt d-1`$ in $`d\ge3`$; the Lean statement adds quantitative $`W^{s,1}`$ bounds for $`0\lt s\lt1`$ in $`d=2`$ | [`SZ16.Theorem12.Stmt`](BoundaryLayers/Statements/Main/SZ16.lean#L26) | [`SZ16.Theorem12.proof`](BoundaryLayers/Proofs/Main/Rates/Assembly.lean#L50) |
| **Both together** ([AKMP], Remark 1.1). Dirichlet problem, $`d\ge2`$: the powered $`L^q`$ rate of the first line with $`\beta=\frac12`$ for $`d=2`$ and $`\beta=1`$ for $`d\ge3`$ | [`Combined.DirichletRate.Stmt`](BoundaryLayers/Statements/Main/Combined.lean#L26) | [`Combined.DirichletRate.proof`](BoundaryLayers/Proofs/Main/Rates/Assembly.lean#L28) |
| **[SZ16], Theorem 1.1.** Neumann problem, $`d\ge3`$: $`L^2`$ rate $`\varepsilon^{1/2-\sigma}`$ for centered loads and $`\bar g\in W^{1,q}`$ for $`1\le q\lt d-1`$. The compatible version gives the rate for the original loads. The same array estimate applies. | [`SZ16.Theorem11.Stmt`](BoundaryLayers/Statements/Main/SZ16.lean#L40)<br>[`SZ16.Theorem11Compatible.Stmt`](BoundaryLayers/Statements/Main/SZ16.lean#L57) | [`SZ16.Theorem11.proof`](BoundaryLayers/Proofs/Main/Rates/Assembly.lean#L56)<br>[`SZ16.Theorem11Compatible.proof`](BoundaryLayers/Proofs/Main/Rates/Assembly.lean#L61) |
| **Centered Neumann problem, $`d\ge2`$.** $`L^2`$ rate $`\varepsilon^{1/4-\sigma}`$ in $`d=2`$ and $`\varepsilon^{1/2-\sigma}`$ in $`d\ge3`$. The planar rate is additional. | [`Combined.NeumannRate.Stmt`](BoundaryLayers/Statements/Main/Combined.lean#L38) | [`Combined.NeumannRate.proof`](BoundaryLayers/Proofs/Main/Rates/Assembly.lean#L35) |
| **[SZ16], Theorem 9.1.** Neumann problem with fixed smooth compatible source and conormal data, $`d\ge3`$: first-order cell and boundary layer expansion, with $`L^2`$ error $`\varepsilon^{3/2-\sigma}`$ | [`SZ16.Theorem91.Stmt`](BoundaryLayers/Statements/Main/SZ16.lean#L73) | [`SZ16.Theorem91.proof`](BoundaryLayers/Proofs/Main/Higher/Assembly.lean#L21) |
| **[SZ17], Theorems 1.1 and 1.2.** $`\bar g\in W^{1,p}(\partial\Omega)`$ for every $`1\lt p\lt\infty`$ (and $`p=1`$ by finite surface measure), $`d\ge2`$, for Dirichlet data and Neumann arrays, with solvability (zero zeroth-order load in the Neumann problem) | [`SZ17.Theorem11.Stmt`](BoundaryLayers/Statements/Main/SZ17.lean#L26)<br>[`SZ17.Theorem12.Stmt`](BoundaryLayers/Statements/Main/SZ17.lean#L42) | [`SZ17.Theorem11.proof`](BoundaryLayers/Proofs/Main/Data/Assembly.lean#L24)<br>[`SZ17.Theorem12.proof`](BoundaryLayers/Proofs/Main/Data/Assembly.lean#L30) |
| **Their consequence.** For each datum, a single representative equal to it surface-almost everywhere is in $`C^{0,\alpha}(\partial\Omega)`$ for every $`0\lt\alpha\lt1`$ | [`SZ17.HolderDirichlet.Stmt`](BoundaryLayers/Statements/Main/SZ17.lean#L56)<br>[`SZ17.HolderNeumann.Stmt`](BoundaryLayers/Statements/Main/SZ17.lean#L66) | [`SZ17.HolderDirichlet.proof`](BoundaryLayers/Proofs/Main/Holder/Assembly.lean#L17)<br>[`SZ17.HolderNeumann.proof`](BoundaryLayers/Proofs/Main/Holder/Assembly.lean#L22) |
| **[Note], Theorem 1.** For both Dirichlet data and first-order Neumann arrays, $`d\ge2`$, there is a representative $`v=\bar g`$ surface-almost everywhere with $`\sup_{\partial\Omega}\Vert v\Vert`$ and its boundary Lipschitz constant each bounded by $`C(\int_{\mathbb T^d}\Vert g(\cdot,y)\Vert_{C^1(\partial\Omega)}^2\,dy)^{1/2}`$. The constant depends on $`d,m,\Omega`$, ellipticity and a coefficient $`C^k`$ bound, with $`k`$ depending only on $`d`$. This is the endpoint $`p=\infty`$ of [SZ17]. | [`Lipschitz.Dirichlet.Stmt`](BoundaryLayers/Statements/Main/Lipschitz.lean#L23)<br>[`Lipschitz.Neumann.Stmt`](BoundaryLayers/Statements/Main/Lipschitz.lean#L29) | [`Lipschitz.Dirichlet.proof`](BoundaryLayers/Proofs/Main/Lipschitz/Assembly.lean#L17)<br>[`Lipschitz.Neumann.proof`](BoundaryLayers/Proofs/Main/Lipschitz/Assembly.lean#L21) |
| **[Note], Theorem 2.** This is sharp. For every $`d\ge2`$, a scalar equation with explicit trigonometric coefficients and data on the unit ball, for which no surface-almost-everywhere equal representative of the homogenized Dirichlet datum, or of the first-order Neumann array, is differentiable along the boundary at $`e_1`$. | [`Lipschitz.Sharp.Stmt`](BoundaryLayers/Statements/Main/Lipschitz.lean#L36) | [`Lipschitz.Sharp.proof`](BoundaryLayers/Proofs/Main/Sharp/Assembly.lean#L19) |

For each `X`, the statement is `X.Stmt` and the theorem is `BoundaryLayers.X.proof : X.Stmt`. Importing `BoundaryLayers` gives all proofs. The [correspondence](docs/correspondence.md) lists the numbered results of the papers and the sections of the proof, with their Lean counterparts. The proofs of the theorems of the first three papers do not use those of the note.

## How close it is to the papers

[AKMP] and [SZ16] prove the rates with the Poisson and Neumann functions of the oscillating operator and their asymptotic
expansions. The formal proof uses no such functions. The rate proofs start with $`L^2`$ estimates, with finite-$`q`$ Dirichlet estimates following by interpolation. Duality gives the $`L^2`$ estimates: the error is tested against smooth
functions, which leads to an expansion of the adjoint solution in $`H^1`$ and of its gradient on the boundary. Near a boundary
point the corrector is compared with the layer in the tangent half-space, and the oscillating integrals are estimated on a cover
of the boundary by balls whose size depends on how well the normal vector is approximated by rational directions. The
regularity $`\bar g\in W^{1,p}`$, $`p\lt\infty`$, is proved once, by the argument of [SZ17], for both problems; the weaker regularity
statements of the other two papers follow from it.

[docs/differences.md](docs/differences.md) lists what we found in the printed definitions and main theorems,
in the arXiv versions named there, and where the formal statements differ. The published versions were not compared.

| Source | Errata | Deviations |
|---|---:|---:|
| [AKMP] | 3 | 6 |
| [SZ16] | 1 | 8 |
| [SZ17] | 3 | 4 |

No erratum changes a rate or a regularity exponent. The errata which matter for the formal definitions concern the formulas for
$`\bar g`$:

- In the formula for the Neumann data, two spatial indices ([SZ16], (6.9)) and the system indices ([SZ17], (3.6)) are
  interchanged. The first has no effect for a scalar equation with a symmetric matrix, the second none for any scalar equation.
- In the formula for the Dirichlet data in [SZ17], (2.13), the inverse of the adjoint matrix should be that of the matrix itself.
  The change can affect systems with a nonsymmetric homogenized normal block. It has no effect for scalar or self-adjoint equations.
- In [AKMP], the tangent half-space and the formula (6.13) are written for the inner normal, while $`n`$ is defined as the outer one. The slope factor is read transposed, as in the indexed kernel formula. The transpose has no effect for scalar equations, but the side of the half-space can have one.

The main deviations: "strictly convex" is read as uniformly convex, with positive principal curvatures; the constants may depend on the domain; the Neumann theorem of
[SZ16] is stated both for data with the mean subtracted and for compatible data; existence and uniqueness of all solutions are
part of the conclusions. The planar SZ16 Dirichlet result includes a quantitative $`W^{s,1}`$ estimate for $`0\lt s\lt1`$, and a separate centered planar Neumann rate is proved.

## What the theorems say

[The main theorems](docs/theorems.md) explains the formal statements and their definitions in words. Smooth periodic coefficients are uniformly elliptic, with no symmetry assumption, and the bounded domain has positive curvature. The rates include unique solvability, the cell correctors and the existence of the homogenized data. Neumann loads are centered or satisfy the compatibility condition.

[The proof](docs/proof.md) gives the argument in ordinary mathematical language, and the [guide](../story) explains it with pictures.

## How it is checked

Lean checks every proof when the library is built. Three other checks can be repeated.

- **Sources.** [`scripts/check-sources.py`](scripts/check-sources.py) scans the shipped Lean sources for forbidden constructs, compares the Challenge and SolutionBasic definitions and statements with those of the library, and checks the declaration headers in Solution. The kernel comparator checks the elaborated theorem types and proofs. [`scripts/test-checks.py`](scripts/test-checks.py) tests the scripts themselves on forged sources.
- **Axioms.** `scripts/check-axioms.py` generates a probe from `scripts/theorems.json` to check that the fourteen library theorems use only the three standard axioms.
- **Comparator.** [`Comparator`](Comparator) states the theorems again, in five files (`Challenge.lean`) which import only
  Mathlib and contain every definition the theorems need. The definitions are copied from the library. Only in the example of
  [Note], Theorem 2 are the proofs that two indices are in range written differently; the file says why. The `sorry`s there, in place of the proofs, are intentional.
  `Solution.lean` proves the same statements from the library. Lean's comparator checks that the two sides agree, and replays
  the proofs in Lean's kernel and in two independent kernels (NanoDa and con-ron). A reader who wants to know what has been
  proved needs to read only a `Challenge.lean`.

The workflows [Build and verify](https://github.com/scottnarmstrong/boundary-layers/actions/workflows/build.yml) and [Comparator](https://github.com/scottnarmstrong/boundary-layers/actions/workflows/comparator.yml) repeat these checks on GitHub.

**What no machine checks.** The kernel checks the formal proofs. AI agents who had not written the formal statements compared them clause by clause with the mathematical statements. A reader can make the comparison using the Challenge files. The note was examined by independent AI reviewers.

## Building

On Linux, install [elan](https://github.com/leanprover/elan), git, Python 3 and Bash. The comparator also needs bubblewrap with working user namespaces. The toolchain `leanprover/lean4:v4.35.0-rc2` is selected by
`lean-toolchain`, and Mathlib is pinned in `lakefile.lean`.

```bash
git clone https://github.com/scottnarmstrong/boundary-layers && cd boundary-layers/lean
lake exe cache get                     # Mathlib build artifacts
lake build BoundaryLayers Comparator   # the library and the comparator files
```

Then the checks:

```bash
python3 scripts/check-sources.py
python3 scripts/test-checks.py
python3 scripts/check-axioms.py
scripts/verify-comparator.sh
```

Each comparator group runs separately. The hosted workflow uses Lake's sandbox.

## Organization

- [`BoundaryLayers/Defs/Main/`](BoundaryLayers/Defs/Main) and [`BoundaryLayers/Statements/Main/`](BoundaryLayers/Statements/Main):
  the main theorems and the definitions they use. Together these files depend only on Mathlib.
- [`BoundaryLayers/Statements/`](BoundaryLayers/Statements) and [`BoundaryLayers/Defs/`](BoundaryLayers/Defs): the 347 background
  theorems of the proof and their definitions, in eleven parts.
- [`BoundaryLayers/Proofs/`](BoundaryLayers/Proofs): the proofs, in the same parts.
- [`Comparator/`](Comparator): the comparator challenges and their solutions.
- [`docs/`](docs) and [`scripts/`](scripts): the documentation and the checks.

| Part | Content |
|---|---|
| `Found` | domains, function spaces, solvability and local estimates at a fixed scale |
| `Cell` | functions on the torus, correctors, flux potentials |
| `Dio` | Diophantine normals, the cover of the boundary, oscillatory integrals |
| `Lip` | a first rate, the Lipschitz estimate at all scales, localized duality |
| `Lift` | layers in half-spaces: existence, decay, weighted estimates |
| `Bdry` | boundary correctors, the expansion in $`H^1`$, comparison with the tangent half-space |
| `Data` | the homogenized boundary data and their regularity |
| `Rate` | the convergence rates and the higher-order expansion |
| `Main` | the proofs of the main theorems from the other parts |
| `Phase`, `Trace`, `Kink` | the theorems of the note: the dependence of the layers on the normal, the Lipschitz bound, and the example |

The comments cite the paper keys and printed result numbers, or lines in the TeX files of the versions listed in [Sources](docs/sources.md). `PROOF §6.4` is Section 6.4 of [proof.md](docs/proof.md). `NOTE §4` is Section 4 of [Homogenized boundary data are Lipschitz](../paper/homogenized-boundary-data.pdf).

## Use of AI

The formalization was directed by **Scott Armstrong**, an author of [AKMP]. The other authors of the first three papers were not involved. GPT-6.2 Sol wrote the Lean proofs. Claude Opus 5.6 organized the work and wrote the texts. The theorems of the note were found, and first proved, by GPT-6.3 Astra. An agent based on Claude Opus 5.6, which refereed this proof, sketched a shorter one, and agents based on GPT-6.2 Sol worked it out; it is the proof in the note, which Claude Opus 5.6 wrote. [`formalization.yaml`](../formalization.yaml) gives more details.

To cite this formalization, use [`CITATION.cff`](../CITATION.cff), together with the relevant papers.

## License

Apache License 2.0; see [`LICENSE`](../LICENSE). One lemma is adapted from
[KAM-dev](https://github.com/scottnarmstrong/KAM-dev) (Scott Armstrong and Zohar Komargodski, Apache License 2.0). Two dyadic-shell proof patterns follow Mathlib’s `Mathlib/MeasureTheory/Function/BorelGrowth.lean` (Stefan Kebekus, Apache License 2.0). The three published papers are not included and are not covered by this license.
