REPORT:

**Neither proposed five-fiber family can give a counterexample.** At \(n=8\), an exact subset count found **304 to 601** eight-point zero sums in each of the 7,168 admissible sets. For \(n=2p\), all 7,563 normalized cases \((p,r,u,v)\) through \(p=31\) had a zero sum using only the four long fibers.

A single certificate criterion rules out both families for all their parameters. Set \(a_i=\lfloor(L_i-1)/2\rfloor\). Seek counts \(0\le t_i\le a_i\) with \(\sum t_i=m\) and \(\sum y_it_i=0\bmod m\). Then \(k_i=2t_i\) selects \(n=2m\) points with zero height sum and even \(D\). Since \(k_i<L_i\),
\[
W=\sum_i k_i(L_i-k_i)\ge\sum_i k_i=2m.
\]
Thus the attainable index sums cover every residue modulo \(m\), so the profile lifts to a zero sum **for every choice of starts**. Exact enumeration found such a profile in every reduced height/length tuple at \(m=4,5,6\): respectively 8 of 8, 6 of 6, and 108 of 108.

For \(m\ge7\), form the sequence with \(a_i\) copies of each \(y_i\bmod m\). Its length \(M\) lies between \(2m-4\) and \(2m-2\), since \(\sum L_i=4m+1\). Hence \(m/2<M-m+1<m\). By the paper’s Lemma 2.5, failure to find the required \(m\)-term zero sum would leave **at most \(2m-2-M\le2\) terms outside two residues**. In the prime family, all five residues are distinct and each occurs, so any two omit at least three terms. In the even-\(m\) family, the two full fibers occupy distinct even residues with \(m/2-1\ge3\) copies each. A pair containing both omits at least three odd-height terms; any other pair omits a full fiber.

This rules out the hypothesis, not counterexamples outside these families.
