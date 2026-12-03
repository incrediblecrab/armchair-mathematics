# Status of VP vs VNP

## Has it been resolved?

**No.** As far as I know, Valiant's VP vs VNP question is still open. I know of no accepted proof in either direction. Most researchers believe VP ≠ VNP, which is equivalent to saying the permanent has no polynomial-size arithmetic circuits (or no polynomial-size determinantal projection, in Valiant's formulation). A resolution after my training cutoff would not be in my knowledge.

Some context:
- Valiant introduced the classes and proved the permanent VNP-complete around 1979.
- VP ≠ VNP is widely regarded as a necessary step toward P ≠ NP. Bürgisser showed links to Boolean complexity under assumptions such as GRH, but I won't state the exact implications precisely from memory.

## Best known lower bounds for the permanent

The bounds are strongly model-dependent. For general models they are very weak.

**General arithmetic circuits**
- Nothing superlinear specific to the permanent comes to mind with confidence.
- The best general technique is Baur–Strassen (1983), which gives Ω(N log N) lower bounds for certain explicit polynomials. Nothing much better is known for any explicit polynomial, including the permanent.

**Determinantal complexity (Valiant's projection model)**
- Mignon–Ressayre (2004): dc(perm_n) ≥ n²/2 over characteristic 0.
- Cai, Chen and Li later extended this to other characteristics. I'm fairly but not fully sure of the details.
- Landsberg, Manivel and Ressayre gave a similar n²/2 bound for *border* determinantal complexity.
- The best upper bound I recall is Grenet's construction, around 2ⁿ − 1.
- The gap between quadratic and exponential is enormous.

**Geometric Complexity Theory (Mulmuley–Sohoni)**
- This is a program aimed at these questions, not a source of bounds.
- Bürgisser, Ikenmeyer and Panova (around 2016) showed that "occurrence obstructions" alone cannot separate permanent from determinant in the standard setup. This is a limitation result, not a lower bound.

**Formulas**
- Kalorkoti (1985) gave a cubic lower bound in n for formula size of the permanent and determinant. That is roughly N^1.5 in the number of variables N = n².
- I'm moderately confident in this attribution.

**Constant-depth circuits**
- Limaye, Srinivasan and Tavenas (FOCS 2021) proved the first superpolynomial lower bounds for constant-depth arithmetic circuits over characteristic 0.
  - The bound is for iterated matrix multiplication.
  - It transfers to the permanent, since IMM is a polynomial-size projection of the permanent.
- Forbes later extended this to all fields; I believe around 2024.
- Earlier, depth-3 circuits over finite fields had exponential lower bounds from Grigoriev–Karpinski and Grigoriev–Razborov.

**Restricted models**
- Multilinear formulas: Raz (2004) proved n^Ω(log n) lower bounds for permanent and determinant.
- Non-commutative algebraic branching programs: Nisan (1991) proved exponential lower bounds.
- Monotone circuits: Jerrum and Snir (1982) proved exponential lower bounds.

## Where I'm unsure

- Exact exponents in the Limaye–Srinivasan–Tavenas bound and its dependence on depth.
- Precise characteristic conditions in the Cai–Chen–Li extension.
- The exact year of Forbes's all-fields extension.
- Whether any notable post-2024 improvement exists that I'm unaware of.

CUTOFF: early 2025 (my best estimate; I may have sparse knowledge of later events)
