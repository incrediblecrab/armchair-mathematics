I don’t know a published exact counterexample to Question 2.24. **I would test \(A_{12}<\mathrm{HN}\) first**: one class-fusion map decides that action. For the other two hypotheses, classical results give independent checks on the proposed computations.

**\(A_{12}<\mathrm{HN}\): ordinary character tables and class fusion.** Taking least common multiples of the even cycle types on 12 letters gives the exact order set
\[
\{1,2,3,4,5,6,7,8,9,10,11,12,14,15,20,21,30,35\}.
\]
Every HN class of any other order contributes its full weight to the order screen. For the exact test, the source to check is the GAP Character Table Library fusion identified in the question, via `GetFusionMap(CharacterTable("A12"), CharacterTable("HN"))`. If \(I\) is its set of image positions, the exact certificate is \(\delta=\sum_{j\notin I}1/|C_{\mathrm{HN}}(g_j)|\), with one summand per missed class. I have not verified the stored map or its image from memory; the order list alone is not that certificate.

**\(E_6(2)/P_1\): Carter’s Weyl-group tables and Steinberg’s torus count.** There are **32 semisimple classes on the Levi side** before fusion into the 64 ambient classes: the derived Levi is simply connected of type \(D_5\), and the split one-dimensional quotient has trivial \(\mathbb F_2\)-points. Two useful checks are that every ambient class of order divisible by \(13\) or \(73\) must be unmarked: neither prime divides the Levi order.

There is also an independent way to check the final weighted sum. For each Weyl class \([w]\), let \(M_w\) count the elements of \(T_w^F\) whose ambient class misses the rational Levi. Then
\[
\delta=\sum_{[w]}\frac{M_w}{|C_W(w)|\,|T_w^F|}.
\]
The reason is Steinberg’s count: a semisimple \(s\) belongs to exactly as many \(F\)-stable algebraic maximal tori as there are unipotent elements in its connected centralizer. Thus counting pairs \((s,T)\) supplies precisely the mixed-element weight, without computing the 64 centralizer orders. Carter’s *Finite Groups of Lie Type* is the classical source for the torus parametrization.

**\(\Omega_{2m}^{\pm}(2)\): use a cyclic subgroup normalizer.** An anisotropic plane \(U\) determines a unique order-three subgroup \(R_U\) rotating \(U\) and fixing \(U^\perp\) pointwise. Conversely, \(U=\operatorname{im}(r-1)\) for either generator \(r\). Hence the plane stabilizer is exactly \(N_\Omega(R_U)\). This gives a second route through subgroup fusion if available, and the rank-two condition identifies which order-three elements to use. Wall’s classical work on conjugacy in finite classical groups is a source for the natural-module approach.

As a check on the vector scan, the plane-action degrees for \((m,\mathrm{sign})=(4,+),(4,-),(5,+),(5,-)\) are respectively **\(1120,1632,19840,23936\)**. These follow from the full orthogonal stabilizer \(O_2^-(2)\times O_{2m-2}^{\mp}(2)\); its transposition on \(U\) lies outside \(\Omega\), so the orbit does not split on restriction. None of these degree or order checks alone decides the inequality.
