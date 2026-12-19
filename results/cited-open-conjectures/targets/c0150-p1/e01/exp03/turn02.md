REPORT:
**No counterexample occurs in the specified range.** All 510 nonisomorphic rival pairs had unequal stable principal specializations at \(q=\tfrac12\): 94 pairs with three blocks, 180 with four, and 236 with five. The contributions selecting every leaf edge agreed at \(q=\tfrac12\) for all 510 pairs, but the agreement did not survive summing over partial leaf selections—even for the 195 pairs with equal three-edge path counts.

**Exact certificate.** Let \(F(C)=\operatorname{ps}(X_C)|_{q=1/2}\). I computed \(F\) by the spine-segmentation recurrence over the rationals, using \(u_k=2^k/(2^k-1)\). Taking \(A\) from \((a,b)\), \(B\) from \((b,a)\), and retaining exactly the block sequences \(r<_{\mathrm{lex}}\operatorname{rev}(r)\), the result was
\[
\prod_{\text{510 pairs}}\bigl(F(A)-F(B)\bigr)
\equiv 624906602 \pmod{1000000007}.
\]
Every denominator is invertible modulo this prime, so the nonzero product certifies that **every factor is nonzero**. For the 35-vertex seed, the two residues in the stated order were \(568498751\) and \(956570959\).

No tie required a full numerator comparison. This exhausts the proposed parameter range, not the unrestricted family; Conjecture 2.11 remains unresolved.
