I don’t know a pre-paper counterexample for formal \(q\). The older constructions give useful controls for all three searches: an explicit classical kernel for the first, a highest-weight vector that survives deformation for the second, and a relation that can be ruled out as a source of rank increase for the third.

1. **\(G(7,4)\), unequal residues: use the Vandermonde derivative model.** The relevant precedents are the classical Artin–Steinberg description of the one-row coinvariant algebra and Hivert–Thiéry’s work on deformed symmetric operators. Write \(u^{[a]}=u^a/a!\). At \(q=0\), the basis map \(\prod_j z_j^{[b_j]}\mapsto\prod_j x_j^{[r_j+7b_j]}\) intertwines \(\sum_j\partial_{z_j}^s\) with \(D_{7s}\). Thus the image of the Vandermonde \(\Delta(z)\) gives the degree-52 kernel line, and the images of its four first derivatives, with their single relation \(\sum_j\partial_{z_j}\Delta=0\), give the degree-45 kernel. These are explicit controls for the classical matrices. On the *hit* side, writing \(z_j=x_j^7\) and factoring out \(x^r\) turns the order-\(7s\) operator into
   \[
   7q\sum_j z_j^s\left(z_j\partial_{z_j}+\frac{r_j+1/q}{7}\right).
   \]
   This is a diagonal action of positive Witt operators with four distinct shifts. I would use the equal-shift deformation as a comparison, not as evidence that the unequal-shift ranks agree.

2. **\(S_6\), three rows: use lattice-diagram determinants as protected vectors.** Garsia–Haiman’s bivariate lattice-diagram construction supplies the determinant model; the following three-variable control follows directly from the lowering rule. Take \(e_1,e_2,e_3\) to be the coordinate triples and set
   \[
   A=\{0,e_1,e_2,e_3,2e_1,e_1+e_2\}.
   \]
   Its divided-power determinant is nonzero and has weight \((4,2,1)\). Because \(A\) is downward closed, every eligible positive lowering produces a repeated determinant row, so the vector is harmonic **for every \(q\)**. Both raising maps kill it too: \(R_1\) can only replace \(e_2\) by \(e_1\) or \(e_1+e_2\) by \(2e_1\), and \(R_2\) can only replace \(e_3\) by \(e_2\). Thus the highest-weight nullity at \((4,2,1)\) must be at least one in both stacks. A loss there would have to involve another vector.

3. **\(G(2,4)\), even sector: separate local relations from mixed-column syzygies.** The classical tools are the quadratic Veronese relation and Smith normal form. Importantly, the suggested single-column relation **survives exactly**: writing \(T_a=x^a(1+qE)\) in one column gives
   \[
   T_aT_b=x^{a+b}(1+q(E+|b|))(1+qE),
   \qquad T_{(2,0)}T_{(0,2)}=T_{(1,1)}^2.
   \]
   This does not give the same identity for the column sums, whose products include mixed-column terms. Those terms are worth retaining in the syzygy search. For an exact test covering *all* lifting orders, take Smith form of the finite hit matrix over \(\mathbb Q[q]_{(q)}\): a nonzero invariant factor divisible by \(q\) is precisely a contribution to rank present at formal \(q\) but absent at zero. This avoids treating vanishing first- and second-order obstructions as proof of equal rank.

None of these controls certifies a rank drop in harmonic dimension.
