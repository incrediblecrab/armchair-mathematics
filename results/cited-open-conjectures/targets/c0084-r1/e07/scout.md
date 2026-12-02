I don’t know an explicit counterexample from the literature, and none of the three proposed searches is itself a certificate. From memory, the following pre-2003 tools give exact tests for all three families.

1. **Finite \(E_7\): Deodhar’s maximal-parabolic Bruhat criterion (1977).** Apply it to the **minimal lifts** of the right cosets: comparison in the \(J\)-quotient is equivalent to comparison in both one-node quotients. Use projected *Bruhat order*, not an unverified dominance test on weights. In Bourbaki numbering, \(W_J\) has type \(A_5\), so there are \(2{,}903{,}040/720=4{,}032\) pairs. The coordinate orbits have sizes \(126\) and \(576\); the first is the root orbit. A useful check on the mask intersection is that exactly **15** labels fix both coordinates, the reflections of the conjugate \(A_5\) stabilizer. They count toward degree, but not as upward moves. For each remaining label, test maximality independently by \(tx(\alpha_j)\in\Phi^-\) for every \(j\in J\).

2. **Affine \(F_4\): the Iwahori–Matsumoto length formula (1965).** It gives a direct way to compute the finite part of the maximal lift without guessing how to break ties on walls. With \(m(p)=t_pu_p\), for each positive finite root \(\beta\),
   \[
   u_p^{-1}\beta<0\quad\Longleftrightarrow\quad \langle\beta,p\rangle\le 0.
   \]
   Indeed, writing \(n=\langle\beta,p\rangle\), the length contribution is \(|n-1|\) for negative sign and \(|n|\) for positive sign; the maximizing signs are realized by the chamber containing \(p-\epsilon\rho^\vee\) for small \(\epsilon>0\). This makes the proposed neighbor test exact: if \(q=p+r\beta^\vee\ne p\), the unique reflection taking \(p\) to \(q\) is \(t_{(\langle\beta,p\rangle+r)\beta^\vee}s_\beta\). Its endpoint is the maximal lift precisely if \(u_q=s_\beta u_p\). The **24** reflections fixing \(p\) count toward full degree regardless of this endpoint test.

3. **Hyperbolic triangle: the geometric representation and strong exchange** (both in Humphreys, *Reflection Groups and Coxeter Groups*, 1990). An integral Cartan matrix in node order \(a,b,c\) is \(\left(\begin{smallmatrix}2&-1&0\\-2&2&-1\\0&-3&2\end{smallmatrix}\right)\). Strong exchange gives every downward reflection endpoint by single-letter deletion from one reduced word. A small check that distinguishes this from cover enumeration: deleting the middle letter of \(aba\) gives \(aa=e\), a genuine reflection edge of length drop three. Since all braid labels are even, generator parity gives the full abelianization \((\mathbb Z/2)^3\). A witness mask avoiding all three one-bit changes rules out every reflection detector; a mask meeting one of them does not establish a detector.

Two facts simplify the **certificate**. First, \(I_w\) is right \(W_J\)-stable for maximal \(w\), so \(d_w(y)\) is constant on each right coset: \(t(yu)=(ty)u\). Thus any positive witness above \(x\) can be replaced by its maximal lift without losing positivity or leaving \([x,w]\). Second, an independent degree check is
\[
q_w(y)=\#\{t:y<ty\le w\}-(\ell(w)-\ell(y)),
\]
because exactly \(\ell(y)\) reflections go down. Count **all** upward labels in this formula; restrict to maximal endpoints only when listing detectors. That distinction is what lets a degree-labeled neighbor list certify a failure rather than merely suggest one.
