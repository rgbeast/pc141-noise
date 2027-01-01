# Development log

This is a summary of the research and verification.

## 31 December 2026

Work on the scalar stress threshold led to a question about exact simultaneous link noise. Applying a backward differential operator to a positive density can introduce signs. We labelled the factors, grouped derivative partitions into connected components and controlled their total absolute weight at a root. A separate proof used ordered derivative estimates on a small support. We implemented the latter in Lean, including a quaternion realization on the periodic torus. The reverse conditional law suggested an auxiliary transition with finite propagation. The two form bounds use different calculations, the posterior score and the conditional variance.

## 1 January 2027

We compared the result with auxiliary-field representations, data augmentation, proximal sampling and gauge heatbaths. The priority claim was narrowed to the prescribed product inverse and quantitative bounds. We checked the derivative counts and both directions of the form comparison, including the distinction between conditional independence at distance two and the pairing identity at distance one.

A further test conditions one link on a fully aligned exterior. The first moment limits the possible scale of independent central noise. Higher characters exclude fixed positive heat time. The argument applies on the full unfrozen torus at positive coupling.

The standalone Lean project removes unrelated imports. A third module uses measures and kernels to derive probability normalization and exact recovery from a one-link identity. It also checks the two scalar scale estimates. The release includes a replay driver and exact radial examples. The [proof guide](LEAN.md) describes the analytic boundary.

The [paper](paper.pdf) distinguishes the conditional spectral implications from the missing physical estimates. OpenAI Codex assisted with mathematics, literature search, implementation, tests and writing.
