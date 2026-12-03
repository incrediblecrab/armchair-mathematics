**Neither proposed unitary action is a counterexample.** Wall’s conjugacy-class theory gives exact lower bounds above \(89/325\) in both dimensions, without needing to resolve any class splitting in \(SU\). I do not have a certified counterexample from the sporadic or Fischer actions.

**1. \(PSU_n(2)\) on cosets of \(Sp_n(2)\): count odd eigenvalue orbits.** The classical source is G. E. Wall, *On the conjugacy classes in the unitary, symplectic and orthogonal groups* (1963). Write \(F(\lambda)=\lambda^{-2}\) on eigenvalues. If \(x\in SU_n(2)\) fixes a projective coset, it is conjugate to \(zh\) for some \(z^3=1\) and \(h\in Sp_n(2)\). Since \(h\) has reciprocal spectrum, the spectrum of \(x\) is stable under \(\lambda\mapsto z^2/\lambda\). This involution commutes with \(F\). It cannot preserve an odd \(F\)-orbit of length greater than one: it would have a fixed point there, but its only fixed point is \(z\), itself an \(F\)-orbit of length one. Thus **a lone orbit of any given odd length \(k>1\) certifies a derangement**, even after allowing all three scalars.

For odd \(n/2<k<n\), each specified \(k\)-orbit occurs in exactly \(1/(2^k+1)\) of \(SU_n(2)\). Indeed, its nondegenerate primary space is unique, its centralizer on that space has order \(2^k+1\), and exactly one third of the full unitary group on the nonzero complement has the required determinant. This last factor cancels the index of \(SU_n(2)\) in the full unitary group.

- **\(n=12\).** For \(k=7,9,11\) there are respectively \((129-3)/7=18\), \((513-9)/9=56\), and \((2049-3)/11=186\) orbits of exact length \(k\), subtracting the roots in proper suborbits. The three events are disjoint by dimension. Hence
  \[
  \delta\ \ge\ \frac{18}{129}+\frac{56}{513}+\frac{186}{2049}\ >\ \frac{89}{325}.
  \]
- **\(n=6\).** The six length-five orbits contribute \(6/33=2/11\). There are also two length-three orbits, the two orbits of primitive ninth roots, with opposite nontrivial determinants. After choosing one, exclude a length-three orbit on the complement. In the required determinant fiber of \(U_3(2)\), exactly one such class must be excluded; it occupies one third of the fiber because its centralizer has order \(9\). The lone-triple contribution is therefore \(2(1/9)(2/3)=4/27\), disjoint from the length-five contribution. Hence
  \[
  \delta\ \ge\ \frac{2}{11}+\frac{4}{27}=\frac{98}{297}\ >\ \frac{89}{325}.
  \]

**2. \(O'N,Ly,Th\): use rational conjugacy in the ordinary *ATLAS of Finite Groups* (1985).** The relevant test is one *rational* class of elements of order \(p\), not necessarily one ordinary class: the powers \(t^a\), \(1\le a<p\), must account for all ordinary order-\(p\) classes. Once this holds, the exact certificate for the centralizer action is particularly short:
\[
\delta(G/C_G(t))=\sum_{i:\,p\nmid c_i}\frac1{c_i},
\qquad c_i=|C_G(g_i)|.
\]
This follows because \(g_i\) fixes a coset exactly when it commutes with a conjugate of \(t\). For \(p=2\), this also settles the **normalizer** action, since a subgroup of order two has no nontrivial automorphism. I have not evaluated the sporadic class sums.

**3. \(Fi_{22}<{}^2E_6(2)\): use centralizer divisibility before attempting full fusion.** An \(H\)-class of \(h\) can cover a \(G\)-class of \(x\) only if the orders agree and \(|C_H(h)|\mid |C_G(x)|\). Applying the same test to corresponding powers can certify additional missed classes before a fusion is known. An independent exact route, if the coset permutation character is available, is to sum \(1/|C_G(x)|\) over the zero classes of \(1_{Fi_{22}}^G\): its value is the number of fixed cosets by definition. I do not know from memory whether that character or the actual fusion was tabulated before the paper, so I would not assign this action a numerical proportion.
