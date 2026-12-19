**Neither quadratic-form action of \(\operatorname{Sp}_6(2)\) is a counterexample.** The exact derangement proportions are \(3355/10368\) on the 36 plus forms and \(4321/13440\) on the 28 minus forms, both greater than \(89/325\). I do not have a certified counterexample from the other proposed actions.

**Symplectic groups: one orthogonal stabilizer suffices to test both signs.** Let \(H=O^+_{2m}(2)\) stabilize \(Q_0\). For \(h\in H\), let \(s(h)\) and \(k(h)\) count the zeros and ones, respectively, of \(Q_0\) on \(\ker(h-I)\), including the zero vector among the zeros. By the refinement construction \(a\mapsto Q_a\), these are exactly the numbers of fixed plus and minus forms. Double-counting pairs consisting of an element and a fixed plus form gives
\[
\delta_+=1-\mathbb E_{h\in H}\frac1{s(h)},\qquad
\delta_-=\mathbb E_{h\in H}\frac{\mathbf1_{k(h)=0}}{s(h)}.
\]
The weight \(1/s(h)\) counts each element fixing a plus form just once across all plus stabilizers. The second identity uses the fact that every symplectic element fixes some refinement: \(Q_0(gv)-Q_0(v)\) is linear and vanishes on \(\ker(g-I)\), so it factors through \(g-I\).

For an explicit certificate at \(m=3\), use the classical \(O^+_6(2)\cong S_8\) model: vectors are even subsets \(A\) of eight letters modulo complementation, with \(Q_0(A)=|A|/2\bmod 2\). The nonsingular vectors are represented uniquely by two-element subsets. For cycle type \(\lambda=(1^{a_1}2^{a_2}\cdots)\), put \(c=\sum_i a_i\). Then
\[
k=a_2+\binom{a_1}{2},\qquad
s+k=\begin{cases}2^c&\text{if all cycles are even},\\2^{c-2}&\text{otherwise}.\end{cases}
\]
Indeed, a fixed vector is represented by an even subset carried to itself or its complement; the complement case occurs only when all cycles are even. With \(z_\lambda=\prod_i i^{a_i}a_i!\), the exact class sums are
\[
1-\sum_{\lambda\vdash8}\frac1{z_\lambda s}=\frac{3355}{10368},\qquad
\sum_{\substack{\lambda\vdash8\\k=0}}\frac1{z_\lambda s}
=\frac1{16}+\frac17+\frac1{15}+\frac1{128}+\frac1{24}
=\frac{4321}{13440}.
\]
For \(m=4,5,6\), the same stabilizer identities require only orthogonal class sizes and the restricted quadratic forms on their fixed spaces, not a class enumeration in the larger symplectic group.

**\(F_4(2)\): ordinary character induction is an independent route to the certificate.** The classical source to consult is the 1985 *ATLAS of Finite Groups*. For an actual subgroup fusion \(f\), the coset permutation character is
\[
(1_H^G)(g_i)=|C_G(g_i)|\sum_{j:f(j)=i}\frac1{|C_H(h_j)|}.
\]
Thus a known decomposition of this specific degree-69,888 permutation character would suffice even without a stored fusion: its zero columns are precisely the derangement classes. Candidate fusions differing only by a target table automorphism give the same answer because centralizer orders are preserved. I do not know the zero columns from memory; neither the index nor the missing prime 13 certifies the proportion.

**Unitary groups: Wall’s class parametrization removes the need for Gram-matrix computations.** G. E. Wall’s 1963 paper *On the conjugacy classes in the unitary, symplectic and orthogonal groups* is the classical source. For a norm-one eigenvalue \(\lambda\), put \(E=\ker(g-\lambda I)\). Unitarity gives \(E^\perp=\operatorname{im}(g-\lambda I)\), so the rank of the Hermitian form on \(E\) is **exactly the number of size-one Jordan blocks at \(\lambda\)**. Positive rank is equivalent to the existence of a nondegenerate eigenline. Consequently, in Wall’s partition data one retains precisely the determinant-one classes having **no part of size one** at any norm-one eigenvalue. Summing their reciprocal centralizer orders in the full unitary isometry group and multiplying by \(q+1\) gives the requested PSU proportion. This keeps the determinant condition exact without needing to resolve any class splitting in SU.
