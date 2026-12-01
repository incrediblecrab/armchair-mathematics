REPORT:

**No counterexample.** All 112 graphs passed over both \(\mathbb Q\) and \(\mathbb F_2\): every dual Chow polynomial had only simple, strictly negative zeros. This rules out H3 for the proposed family, not Conjecture 7.3 in general.

| Cone edges \(16,26\) | Graphs with \(125\) intact | Graphs with \(125\) broken | Square-free degree of \(H^*\) | Sturm variations at \((-\infty,0,+\infty)\) |
|---|---:|---:|---:|---|
| Absent | 29 | 27 | 7 | \((7,0,0)\) |
| Present | 29 | 27 | 8 | \((8,0,0)\) |

The torsion changed the polynomial in **every matched graph**: every gamma coefficient was strictly larger over \(\mathbb Q\) than over \(\mathbb F_2\). The proposed \(125\) interaction was visible directly: the span of its three cone columns met the span of \(U\) in dimension one over \(\mathbb Q\), but dimension zero over \(\mathbb F_2\).

Despite those changes, both fields shared an exact root certificate. All gamma cubics had signs \(+,-,+,-\) at \(0,-1/16,-1/4,-1\); all gamma quartics had those same signs and were positive at \(-8\). Thus each interval between successive test points contained a distinct negative gamma root.

I computed \(H^*\) by Theorem 4.1 from the flats of each restriction, using all \(65{,}536\) subset ranks of the largest matrix per field. Independent matrix elimination and flag-\(h\) enumeration reproduced all 224 polynomials.
