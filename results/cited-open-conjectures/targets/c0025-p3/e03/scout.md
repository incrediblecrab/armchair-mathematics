**The four proposed \(\mathrm{PSp}_4(q)\) actions can all be ruled out.** Exact lower bounds for their derangement proportions, in order \(q=3,5,7,9\), are
\[
\frac{14}{45},\qquad \frac{49}{156},\qquad \frac{97}{300},\qquad \frac{141}{410}.
\]
Each exceeds \(89/325\). I have no certified counterexample from the Tits or unitary actions.

**Symplectic decompositions.** The useful classical sources are G. E. Wall’s *On the conjugacy classes in the unitary, symplectic and orthogonal groups* (1963) and Carter’s *Finite Groups of Lie Type* (1985). The shortcut is to test \(g^2\): if \(g\) preserves an unordered decomposition, then \(g^2\) preserves each plane. Work in \(\mathrm{Sp}_4(q)\), since quotienting by the center does not change the proportion.

- In the irreducible torus of order \(q^2+1\), every \(g\ne\pm I\) has irreducible square: \(4\nmid q^2+1\), and the torus intersects \(\mathbb F_{q^2}^{\times}\) only in \(\{\pm1\}\). These elements have centralizer the torus and four Frobenius parameters per class, contributing \((q^2-1)/(4(q^2+1))\).
- For \(q=5,7,9\), take a generator \(a\) of \(\mathbb F_{q^2}^{\times}\) acting by multiplication on a Lagrangian plane and contragrediently on its dual. Since \(|a^2|=(q^2-1)/2>q+1\), the two summands for \(g^2\) are irreducible and nonisomorphic. They are its only invariant planes, and both are isotropic. This adds a disjoint mass of \(\varphi(q^2-1)/(4(q^2-1))\): the centralizer has order \(q^2-1\), with parameters \(a,a^q,a^{-1},a^{-q}\) per class.
- For \(q=3\), use one regular unipotent class and its negatives instead. The square still has a single Jordan block of size four, so it cannot preserve a nondegenerate plane and its complement. The centralizer has order \(2q^2\), giving additional mass \(1/q^2\).

**Tits group.** The 1985 *ATLAS of Finite Groups* is the starting point for class sizes and power maps. An embedding-sensitive alternative to class fusion is a **table of marks**. For the actual stabilizer \(H\), the exact proportion is
\[
\delta(T\curvearrowright T/H)=
\sum_{\substack{[C]\text{ cyclic in }T\\(T/H)^C=\varnothing}}
\frac{\varphi(|C|)}{|N_T(C)|}.
\]
Indeed, every generator of \(C\) fixes exactly the cosets fixed by \(C\). Thus the marks for \(T/H\) select the terms without requiring any assignment of order-13 class labels. I do not know the two embedding-specific zero lists from memory.

**Unitary nonsingular lines.** Wall’s class parametrization and Jason Fulman’s *Cycle indices for the finite classical groups* (1999) are the relevant tools. One useful simplification of the proposed determinant calculation is to put \(R=B/A\) and Fourier-expand the determinant filter. Grouping characters of \(C_r\) by their order gives
\[
\delta=[u^d]\left(
\frac{R(u)^r}{1-u}
+\sum_{\substack{m\mid r\\m>1}}\varphi(m)
  \left(\prod_{\xi^m=1}R(\xi u)\right)^{r/m}
\right).
\]
The term indexed by \(m>1\) has only degrees divisible by \(m\). This explains why the coprime shortcut works and precisely which corrections must be retained at \(d=r\). The restriction must remain **no part of size one**, not **no norm-one eigenvalue**: a larger Jordan block can have an eigenline without providing a nonsingular one. I do not have the five evaluated coefficients, so this reduction does not exclude those parameters.
