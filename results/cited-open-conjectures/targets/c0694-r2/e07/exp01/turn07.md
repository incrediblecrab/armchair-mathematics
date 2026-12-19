REPORT:

**The overlapping-\(A_6\) test is feasible.** I found an exact rational distribution on compatible subsets of all \(2{,}520\) elements of \(A_7\). Restricting one draw to the two \(A_6\) subgroups gives agreement on their 60 shared permutations and enforces every cross-subgroup conflict. All 772 three-center coverage equations have exactly zero residual. Thus this overlap is ruled out as an obstruction at \(n=16\); it does **not** give a counterexample to the conjecture.

**Distribution.** Use the 11 packs and rational weights printed in Turn 4. To regenerate the packs without transcribing their permutations, index \(A_7\) from zero in lexicographic image-list order on labels \(0,\ldots,6\). Initialize NumPy `Generator(PCG64(763982))`. For each \(j=1,\ldots,67\), draw `h = rng.integers(13,32)`, then scan `rng.permutation(2520)`. Accept each permutation \(e\) unless \(ef^{-1}\) is a 3-cycle or double transposition for an already accepted \(f\); stop at \(h\) acceptances or exhaustion. Keep packs \(j=3,12,23,25,30,31,32,38,42,64,67\), in that order. Their sizes are \(23,22,18,22,21,21,16,20,25,23,20\).

Choose \(D_j\) with its certified weight, independently choose uniform \(s\in S_7\) and \(a\in A_7\), and return
\[
(D_j^s a)\cap U,\qquad U=\{g\in A_7:g(5)=5\ \text{or}\ g(6)=6\}.
\]
The weights sum to one and give \(\mathbb E|D_j|=21\). Hence **each permutation has marginal \(21/2520=1/120\)**, not merely the correct average over \(U\). The restriction has expected size \(11/2\), with expected size \(1/2\) in the intersection. Its realized sizes range from 1 to 10; the empty set was allowed and receives weight zero.

**Exact certificate.** For a pack with \(b\) unordered triples in a given rerooted orbit, let \(d\) count the ordered pairs \((u,v)\) for which \((1,u,v)\) represents that orbit in \(A_7\). The unconditional inclusion probability for any specified triple in the orbit is \(6b/(2520d)\). I matched these probabilities to the conditional moments divided by 120, using the analogous factor of 2 for pairs. This linked 170 triple coordinates and four pair coordinates to the packing distribution without fixing the old witness. The restricted master had 796 positive unknowns: 785 moments and 11 weights. Its columns had rank 796 modulo 32749; after rational reconstruction, clearing denominators gave **zero integer residual on every row**, with all supported entries positive. The `MOMENT_SUPPORT_HEX` and `PACK` lines in Turn 4 specify the certificate, including the support needed to reconstruct the remaining moments by linear equations.

Both ways to cover a marked 4-cycle still occur. The exact mass of the 5-cycle branch is
\[
\frac{28208186867289692265494737215560222099671779052328526009668038901921803921}
     {68830120404258329189868079725641681991636837162093811796292899283868822773};
\]
the \((4,2)\) branch gets the remainder. These are local probabilities, approximately \(0.410\) and \(0.590\), not a selection of \(14!\) compatible centers in \(A_{16}\).
