# Proof guide

[Paper](paper.pdf) · [Script](verification/check.sh) · [Replay](verification/Replay.lean) · [Transcript](verification/results.txt)

The formalization uses Lean 4.35.0 and [Mathlib at 56a0058](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). Section 3 supplies a second proof of the differential part of Theorem 1. The first proof by connected components is independent of the formalization.

## Entry points

| Module | Result | Content |
|---|---|---|
| [JetBounds](JetBounds.lean) | `TraceOverlap.Resolve.Model.jets_bound` | Mixed derivative estimate for legal operator words |
| [JetBounds](JetBounds.lean) | `Model.density` and `Model.ratio` | Strict positivity and relative change in a commutative algebra with marked coefficient bounds |
| [WilsonDensity](WilsonDensity.lean) | `Periodic.bare_formula` | Actual Wilson plaquette exponential, including the constant shift |
| [WilsonDensity](WilsonDensity.lean) | `Periodic.resolved`, `Periodic.one_more`, `Periodic.uniform` | Pointwise results at every unit field, the last at $\epsilon=1/800$ |
| [WilsonNoise](WilsonNoise.lean) | `Periodic.sampling` | A probability measure for the precursor and recovery of the normalized original law under a one-link hypothesis |
| [WilsonNoise](WilsonNoise.lean) | `noise_cap`, `chord_bounds` | Scalar bounds in Section 4 given the first moment test and gamma multiplier |

The last two modules use namespace `TraceOverlap.WilsonJets`.

## From the abstract estimate to actual links

The model takes derivatives with their product rules, a commuting inverse factor, initial positivity and a local representation of each logarithmic derivative by at most six bounded coefficients. It does not assume positivity after any differentiation. A legal word has load at most $4B$ on each subset of at most four links. Each derivative adds one unit and each inverse factor two. A marked multiplier accounts for a differentiated face. `Model.Move.derivative` and `Model.Move.strike` move it through a word. `Model.Estimates.advance` first handles words containing derivatives and then compares the pure factors. This order is important for the induction.

In the concrete model smooth functions live on the ambient product of quaternion spaces. Each `D e i` uses the Fréchet derivative in a field with only one nonzero component $x_e b_i$. The proof computes the brackets of the three axes and verifies commutation with the sum of squares. The geometric identification of the restricted square sum with the round Laplacian uses the orthonormal geodesic frame on the sphere.

The generic box construction permits fixed unit factors. The specialization `Periodic` uses sites `Fin 4 → ZMod J`, with `J > 1` and a common period. It verifies distinct links per square and incidence at most six. The reverse link is a quaternion conjugate. The unnormalized exponential is $\exp[-\beta\sum_q(1-\operatorname{Re} U_q)]$, differing from the paper's unnormalized density by a constant. The paper treats rectangular periods at least four. A list $u$ of link indices prescribes the order of the factors. `undo` applies the head first. The hypothesis $2\,\mathrm{count}_u(e)\le B$ holds at each link separately. A list containing $N$ copies per link gives the full theorem.

## Probability and analytic input

`Frame` supplies a probability measure $\mu$, a unit configuration at each sample point, measurability and integrability of smooth evaluations. For the application take the product of unit spheres with Haar probability. Compactness supplies integrability. `Frame.WeakInverse` asks of the Markov kernel $R_e$ only that, for a smooth $f$ with $f,A_e f$ strictly positive, every measurable set $C$ satisfy

$$\int (A_e f)(x) R_e(x,C)\,d\mu(x)=\int_C f(x)\,d\mu(x).$$

Here $A_e=1-t\Delta_e$. In the paper this follows from the self-adjoint resolvent on Haar space. This hypothesis is local in the operator index and independent of the Wilson action. `Frame.single` gives equality of measures. `Frame.cancel` peels a list of factors in reverse order, relying on positivity for the sublists. `Frame.recover_mass` uses the Markov property. `Frame.sample` proves equality with one shared normalizing constant, including its positivity and finiteness. `Periodic.sampling` supplies all sublist positivity proofs from `Periodic.resolved`.

No actual heat kernel construction or product independence axiom is hidden in the proof. Identifying these kernels with independent gamma-time heat convolutions is done on paper. The geometric heat estimates, Fourier obstruction, conditional moment argument, transition, comparisons and spectral implications in Sections 4–6 are outside the kernel verification apart from the two scalar lemmas.

## Rechecking

Run the commands in [README](README.md). The driver loads private proof bodies for three modules, imports the external base and replays the local declarations. It checks the axiom closure and seven named roots. For five roots it also checks specific intermediate dependencies. Generated declarations contribute to the counts. Lean and Mathlib form the imported base. The [Python script](verification/check_scale.py) uses exact rational coefficients in the radial identity $\Delta f=(1-u^2)f''-3uf'$ for six aligned faces and a single isolated plaquette. In the latter example all four variables give the same radial Laplacian. These finite tests provide no premises to Lean.
