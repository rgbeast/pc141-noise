# Independent noise on every link of the four-dimensional SU(2) Wilson measure

[Paper (PDF)](paper.pdf) · [LaTeX](paper/main.tex) · [Lean guide](LEAN.md) · [Wilson lattice](WilsonDensity.lean) · [Probability](WilsonNoise.lean) · [Verification](verification/results.txt) · [Work log](log.md)

**Grigory I. Rubtsov** · Institute for Nuclear Research of the Russian Academy of Sciences · [ORCID](https://orcid.org/0000-0002-6106-2673)

Can one give each link an independent random rotation of prescribed size and still obtain the exact interacting Wilson law? Yes, provided one starts with a different positive density. This repository gives two proofs of positivity, a bound on the possible noise scale and an application to auxiliary dynamics.

## Main result

Let $p$ be the density relative to product Haar on a finite four-dimensional periodic lattice, with plaquette weight $\exp(\beta\operatorname{ReTr}U/2)$ and $\beta\ge0$. The result allows arbitrary fixed exterior links. Write $\Delta_e$ for the nonpositive round Laplacian on a free link. Choose integer $N\ge\max(4,\lceil\beta/2\rceil)$, $0<\epsilon\le1/800$ and $t=\epsilon/(2N)^2$.

$$p_*=\prod_e(1-t\Delta_e)^N p>0,\qquad p=\prod_e(1-t\Delta_e)^{-N}p_*.$$

Both densities have mass one. At every intermediate step the relative change on adding one inverse factor is at most $300\epsilon$. Draw a precursor with density $p_*$. From each link independently run the heat process for a gamma time of shape $N$ and scale $t$. The result has density $p$. The original links retain their interactions.

* **Scale.** At minimal $N$ and fixed $\epsilon$ the mean heat time has order $1/\beta$. On an unfrozen torus any representation by independent gamma heat noise of integer shape satisfies $Nt\le 1/[3(4\beta-1)]$ for $\beta>1/4$. A strictly positive deterministic time is impossible for $\beta>0$.
* **Locality.** The reversible transition obtained by sampling the precursor conditionally and adding fresh noises enlarges supports by at most one step in the graph of links sharing plaquettes. Theorem 4 compares its Dirichlet form with the weighted Laplacian. Existence of this transition does not ensure efficient simulation.
* **Scope.** Corollaries 5–6 give a conditional route to a spectral threshold relevant to [PC-141, YM-E2](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E2/). The required weak spectral inequality and the detector hypotheses for the selected family remain open here. The auxiliary transition acts on the Euclidean field and differs from the physical transfer.

[Earlier auxiliary-field work](https://arxiv.org/abs/1409.8442) already gives conditional independence. The feature studied here is a common central noise kernel and a strictly positive precursor on the original group configuration space. See the [bibliography](paper/references.tex).

## Reproduction

Use Lean 4.35.0 via elan, the pinned Mathlib and Python 3 with its standard library. From the repository root run

```sh
sha256sum -c SHA256SUMS
lake exe cache get
bash verification/check.sh
```

Omit the cache command if the dependencies are built. The script runs exact finite examples, builds the Lean modules and replays local declarations in the kernel. The [guide](LEAN.md) specifies which claims depend on analytic inputs. To rebuild the paper, run `bash paper/build.sh` with TeX Live, Latin Modern and microtype. PDF bytes may depend on the TeX distribution.

## Attribution

The proposed distribution terms are [Apache-2.0](LICENSES/Apache-2.0.txt) for code and [CC BY 4.0](LICENSES/CC-BY-4.0.txt) for the paper and documentation. See [LICENSE](LICENSE), [NOTICE](NOTICE) and [CITATION.cff](CITATION.cff).
