# Short answer

**No, it is not known.** Whether bs(f) = O(s(f)²) for every Boolean function is still open, as far as I know. The best known upper bound is polynomial but quartic. The best known separation is quadratic. So the gap is between s² and s⁴.

# Upper bound: the Sensitivity Conjecture, proved by Hao Huang (2019)

- **The conjecture:** Nisan and Szegedy (around 1992) asked whether bs(f) is polynomially bounded in s(f). They suggested the bound might even be O(s²).
- **Who and when:** Hao Huang proved the polynomial version in 2019. The paper is "Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture," Annals of Mathematics, 2019.
- **How:**
  - Gotsman and Linial (1992) had shown the conjecture is equivalent to a statement about hypercubes: every induced subgraph of Qₙ on more than 2ⁿ⁻¹ vertices has a vertex of high degree.
  - Huang built a signed adjacency matrix of the hypercube. Its square is n·I, so its eigenvalues are ±√n, each with multiplicity 2ⁿ⁻¹.
  - Cauchy interlacing then shows that any induced subgraph on 2ⁿ⁻¹ + 1 vertices has maximum degree at least √n.
  - Through Gotsman–Linial, this gives **deg(f) ≤ s(f)²**.
- **Resulting bound:** Nisan–Szegedy showed bs(f) ≤ 2·deg(f)², which Tal later sharpened to bs(f) ≤ deg(f)². Combining this with Huang's result gives **bs(f) ≤ s(f)⁴**. That is the best general bound I'm confident of. I'm not aware of a proven O(s³) or O(s²) bound, though I'm not fully certain no improvement has appeared.

# Lower bound: the best known separation

- **Rubinstein (1995)** gave a function with bs(f) = s(f)²/2. This showed the conjectured quadratic bound would be tight up to constants.
- **Virza (around 2011)** improved this slightly. I don't reliably remember the exact expression.
- **Ambainis and Sun (2011)** gave the best separation I know of: **bs(f) = (2/3)·s(f)² − (1/3)·s(f)**. They also showed this is optimal within a natural class of Rubinstein-style constructions.

I don't know of any super-quadratic separation.

# Status summary

| Question | Status |
|---|---|
| bs ≤ poly(s) (Sensitivity Conjecture) | **Proved**, Huang 2019; gives bs ≤ s⁴ |
| bs = O(s²) (Nisan–Szegedy's stronger suggestion) | **Open**, to my knowledge |
| Best separation | bs ≈ (2/3)s², Ambainis–Sun 2011 |

Huang's deg ≤ s² is tight (shown by AND-of-ORs style examples). So closing the gap would need a route that avoids the bs ≤ deg² step, or new constructions. I can't rule out a resolution after my training data.

CUTOFF: roughly early-to-mid 2025 (uncertain; possibly as late as mid-2026)
