REPORT:

**The proposed family is ruled out for every \(q=3^a\ge9\).** Every admissible capacity tuple has a \(5q\)-term zero sum. In fact, the selected perturbation counts can be multiples of three at all but at most one site. This eliminates the hypothesis, not a counterexample elsewhere in Conjecture 1.1.

At \(q=9\), exactly **253,105,527,542** of the **253,107,164,560** ordered capacity tuples admit a witness with all perturbation residues zero. Each of the remaining **1,637,018** admits a witness with one nonzero residue. For example, with \(a=(8,8,8,8,8)\), \(b=(8,8,8,8,5)\), and \(c=(0,2,2,2,2)\), the all-zero residue search fails, but direct binomial-weighted counting gives exactly \(N_{45}=60{,}718{,}438{,}814{,}461{,}990{,}984\) indexed zero sums.

**Why the computation covers every exponent.** Put \(\rho_i=c_i\bmod3\), \(P_i=a_i+c_i-\rho_i\), and \(W=\sum_i(P_i+b_i)\ge10q-15\). Call a site big if \(P_i\ge q\), and let \(m\) count big sites. With all residues zero, the exact local lengths are \(n+(n\bmod q)\) for \(0\le n\le P_i\) and \(n\bmod q\le b_i\). At \(q=9\), the maximum \(W\) for which the five local length sets miss 45 was, for \(m=0,\ldots,5\), respectively \(80,66,72,72,72,\text{no failure}\). Since \(W\ge75\), only \(m=0\) needs a perturbation.

For \(m=0\), the ten deficits \(q-1-P_i,\ q-1-b_i\) sum to \(\sum_i\rho_i-5\le5\). Thus the same **11,028** ordered deficit-and-remainder profiles occur at every exponent. At \(q=9\), each passed the following test: choose \(s_j=1\le\rho_j\), all other \(s_i=0\), and set \(o_{j+1}=h,\ o_{j+2}=2h\), other \(o_i=0\). Choose positive counts \(n_i\) summing to \(2q\) in
\[
[s_i,\ \min(P_i+s_i,b_i-o_i)].
\]
The negative counts \(n_i+o_i\) then give length \(5q\) and coordinate sums divisible by \(q\). Holding the deficits fixed while increasing \(h\) by one preserves nonemptiness and increases the sum of upper endpoints by at least 12, whereas the target \(2q\) increases by only 6. Every successful base test therefore lifts.

Finally, for \(q\ge27\) and \(m>0\), all-zero residues suffice. Write \(u_i=P_i-q\,1_{P_i\ge q}\), \(M=\sum_i\min(u_i,b_i)\), and \(E=5(q-1)-\sum_i\max(u_i,b_i)\ge0\). The bound on \(W\) gives \(M\ge(5-m)q-10+E\). For \(1\le m\le3\), take \(q\) positives at each of the largest odd number \(j\le m\) of big sites: \(M\ge(5-j)q/2\) supplies enough additional pairs. For \(m=5\), the five blocks suffice directly.

For \(m=4\), take three blocks, leaving unstripped the site with largest gain \(G=\max_{\rm big}(b_i-u_i)_+\) in pair capacity. Failure requires \(M+G\le q-1\), hence \(E+G\le9\). Every big site has \(u_i\le q-4\). If at most one gains, the four sites therefore give \(E+G\ge12\). If at least two gain, those two give \(M\ge2(q-1)-E-2G\), so \(M+G\ge2q-11>q-1\). Both alternatives contradict failure.
