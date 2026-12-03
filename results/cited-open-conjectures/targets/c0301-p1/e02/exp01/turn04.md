REPORT:

**No counterexample. Yao’s stated identity matches KRTW Conjecture 4.2 for every boundary vector, with no change of weight.** The proof citation is Olivia X. M. Yao, [*Proofs of eight conjectures of CMPP and KRTW on coloured partitions*, arXiv:2612.01028v1](https://arxiv.org/abs/2612.01028v1), **§6**, for Conjecture 1.5, equation (1.8). Page 6 states the identity; page 8 identifies §6 as proving the type \(D\) product. The supplied text stops during Lemma 5.2, and no local copy of §6 was found. I could verify the statement and its scope, but not independently inspect the final proof. Theorem 2.13 is the interval generating-function identity, not the arbitrary-boundary product theorem.

**Array match.** Keep \(n,q,(k_0,\ldots,k_n)\) unchanged and set \(z=1\). In both models, row \(c\) of \(2n-1\) contains exactly the labels \(j\ge-1\) with \(j+c\) odd. The fixed entries are \(f_{-1}^{(2s)}=k_s\) and \(f_0^{(2s-1)}=k_0\delta_{s,1}+k_n\delta_{s,n}\). Every path visits one cell per row, changes label by \(\pm1\), and has sum at most \(k=\sum_s k_s\), **including** the fixed entries. Yao’s (1.4) weights only positive labels: \(|\pi|=\sum_{c,j\ge1}j f_j^{(c)}\). Thus the identity map on frequency arrays preserves admissibility and weight. As an exact check, for \((1,0,2,1)\), taking only \(f_1^{(4)}=2\) gives weight \(2\) and maximum path sum \(4\); adding \(f_1^{(2)}=1\) gives weight \(3\) and maximum \(5\), hence is inadmissible in both models.

**Product match.** Put \(Q=q^{2(k+n)}\), \(\lambda_i=\sum_{s=i}^n k_s\), and \(h_i=\lambda_i+n-i+\tfrac12\). The prefactor in both statements is \((Q;Q)_\infty^n/[(q^2;q^2)_\infty(q;q)_\infty^{n-1}]\). Each \(i<j\) contributes one theta factor for each exponent
\[
h_i-h_j=\lambda_i-\lambda_j-i+j,\qquad
h_i+h_j=\lambda_i+\lambda_j+2n-i-j+1.
\]
There is no deduplication. For the boundary above, the modulus is \(14\) and the exponent pairs are \((1,10),(4,7),(3,6)\); the theta factor at \(7\) supplies **two** copies of \(1-q^7\).

**Scope.** Individual \(k_i=0\) are expressly allowed. For \(n=1\) the boundary entries coincide and add to \(k_0+k_1=k\); both sides give the bounded-multiplicity product for even parts. For \(k=0\) only the empty partition survives. I checked exact numerator–denominator cancellation in every residue for \(1\le n\le32\); for every \(n\ge2\) it also follows from KRTW Proposition A.2 at \(\Lambda=0\), whose character is \(1\). The evidence favors equality. The only unverified point is the §6 proof itself, not a mismatch of objects, parameters, or coefficients.
