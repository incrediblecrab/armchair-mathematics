REPORT:
**The six-disjoint-petal construction gives no counterexample, for any \(n\) or core \(K\).** Its downward closure has exactly \((1+6(2^2-1))2^{|K|}=19\cdot2^{|K|}\) holes, against the benchmark \(2^c=16\cdot2^{|K|}\). But each of the 15 unions \(U_{ij}=K\cup P_i\cup P_j\) already has size \(c\), so compatibility requires every \(U_{ij}\) to **equal** a translate of \(G\setminus B\).

An exact Gram determinant calculation eliminates the core. For any character \(\chi\), put \(b=\sum_K\chi(x)\), \(z_i=\sum_{P_i}\chi(x)\), and \(q_{ij}=|b+z_i+z_j|^2\). Translates have equal \(q_{ij}\), so for four distinct indices,
\[
0=q_{ik}-q_{i\ell}-q_{jk}+q_{j\ell}
  =2\operatorname{Re}\!\left((z_i-z_j)\overline{(z_k-z_\ell)}\right).
\]
Thus in **each perfect matching** of the six indices, the three matched differences are pairwise orthogonal in \(\mathbb R^2\). Their Gram determinant is both zero and the product of their squared lengths. Every matching must therefore contain an equal-sum pair.

For the faithful character, a nonzero sum \(s=u+v\) of two unit roots determines their product \(uv=s/\bar s\), hence the unordered pair. Since the petals are disjoint, only zero sums can repeat. If exactly \(m\) sums vanish, counting matchings that pair each zero with a distinct nonzero gives respectively
\[
15,\ 15,\ 12,\ 6,\ 0,\ 0,\ 0 \qquad(m=0,\ldots,6)
\]
matchings with no equal-sum pair. Hence **at least four petals are antipodal**.

For the squared character, those four petals \(\{u,-u\}\) have four distinct sums \(2u^2\): equality would make two petals identical. Group the six squared-character sums by equal value. No block has length four, so matching positions \(1\!:\!4,\ 2\!:\!5,\ 3\!:\!6\) gives three unequal pairs, contradicting the same determinant certificate.

The formal \(19/16\) gain is therefore unattainable regardless of core growth. A six-generator win in the stated profile would need a normalized penalty strictly between \(0\) and \(3/4\); this computation does not settle those cases or the general conjecture.
