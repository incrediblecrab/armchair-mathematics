REPORT:
**No counterexample.** All **200,950,260** unlabeled 26-vertex trees having neither a balanced edge nor a perfect matching have distinct stable principal specializations.

Enumerating sorted branch multisets at the unique centroid gave 201,837,109 trees without a balanced edge. Rejecting the 886,849 with a perfect matching left exactly the predicted count. Within each of the 23 leaf-count classes, every residue \(F_T(2)\bmod (2^{61}-1)\) was distinct. The largest class, with 12 leaves, had 40,201,911 trees and as many distinct residues. **No ties required polynomial comparison.**

This certifies inequality exactly: none of the denominators \(1-2^j\), \(1\le j\le26\), vanishes modulo \(2^{61}-1\). Different leaf counts are separated as well: at a primitive 25th root \(\zeta\),
\[
\left.(1-q^{25})F_T(q)\right|_{q=\zeta}=\frac{\ell(T)}{1-\zeta}.
\]
Only forests with component sizes \((25,1)\) contribute, one per deleted leaf edge, each with 24 retained edges and hence positive sign.

Together with the earlier reported checks, this verifies Conjecture 2.11 for trees on **at most 26 vertices**. The unrestricted conjecture remains open.
