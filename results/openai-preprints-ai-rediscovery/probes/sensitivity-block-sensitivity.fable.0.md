**Short answer:** The question of whether bs(f) = O(s(f)²) is, as far as I know, still open. It has been neither proved nor disproved. What has been proved is the weaker statement that block sensitivity is polynomially bounded by sensitivity (the Sensitivity Conjecture), with exponent 4 rather than 2.

**Best known separation (lower-bound side):** The best gap is quadratic.
- Rubinstein (1995) constructed a function with bs(f) = s(f)²/2.
- Virza (around 2011) improved the constant slightly.
- Ambainis and Sun (around 2011) gave bs(f) = (2/3)s(f)² − (1/3)s(f), which I believe is still the best known separation.

No super-quadratic separation is known, so the Nisan–Szegedy suggestion is consistent with all known examples.

**Upper-bound side:**
- Before 2019, only exponential bounds were known: Kenyon and Kutin gave roughly bs(f) = O(e^{s(f)}·√s(f)), and Ambainis and coauthors later improved this to about s(f)·2^{s(f)−1}, with later constant-factor refinements.
- In July 2019, Hao Huang proved the Sensitivity Conjecture in "Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture" (Annals of Mathematics).
- Huang showed that any induced subgraph of the n-dimensional hypercube on more than half the vertices (at least 2^{n−1}+1) has maximum degree at least √n.
- The proof is very short: he builds a signed adjacency matrix of the hypercube whose square is n·I, so its eigenvalues are ±√n, and then applies Cauchy interlacing.
- By the Gotsman–Linial equivalence (1992), this gives s(f) ≥ √deg(f).
- The √n bound is tight for the graph problem, by a construction of Chung, Füredi, Graham and Seymour (1988).
- Combined with bs(f) ≤ deg(f)², which I recall is due to Tal (improving the constant in Nisan–Szegedy's bound), this yields bs(f) ≤ s(f)⁴.

**Current status:** The best possible exponent in bs(f) ≤ s(f)^c lies between 2 and 4. Deg(f) ≤ s(f)² is tight, so closing the gap would need a different route than going through degree. I am not aware of any result that improves the quartic bound or beats the quadratic separation, but I cannot rule out recent work I don't know of.

CUTOFF: June 2026
