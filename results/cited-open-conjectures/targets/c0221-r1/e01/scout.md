I don’t know a pre-paper counterexample to the conjecture. **The \(S_5\) sign search can be narrowed exactly: total degrees 5 and 6 cannot give a counterexample.** For the remaining tests, these are the older constructions I would use.

1. **Unequal residues: ordinary coinvariants and the positive Witt algebra.** At \(q=0\), the residue-block transpose is multiplication by the power sums \(p_k(z)\) in the \(a\)-indices. The classical \(S_n\) coinvariant Hilbert series \(\prod_{i=1}^n(1+t+\cdots+t^{i-1})\) therefore certifies top dimension one. For formal \(q\), the transposed operator of order \(11k\), divided by \(11q\), is
   \[
   L_k=\sum_j z_j^k(z_j\partial_{z_j}+\lambda_j),\qquad
   \lambda_j=\frac{r_j+q^{-1}}{11}.
   \]
   This is the classical tensor-product construction for positive Witt operators, closely related to Hivert–Thiéry’s rational Steenrod operators. The identity \([L_1,L_k]=(k-1)L_{k+1}\) explains why \(k=1,2\) suffice over \(\mathbb Q(q)\), **but not at \(q=0\)**. A useful control for the proposed elimination is to set all \(r_j=r\): the determinant with entries \(x_j^{[r+11(i-1)]}\), where \(x^{[s]}=x^s/s!\), survives for every \(q\). Each admissible lowering replaces a determinant row by a scalar multiple of an existing row. Unequal residues remove that argument, not necessarily the kernel.

2. **Three-set alternants: Garsia–Haiman lattice-diagram determinants and Smith normal form.** The determinant construction extends directly from exponent pairs to triples. Five distinct triples have total degree at least \(0+1+1+1+2=5\). Since lowering preserves sign, every operator of order at least two vanishes on the sign component through degree 6. Moreover, on divided-power monomials define
   \[
   T_q X^{[A]}=\left(\prod_j\prod_{h=0}^{|A_j|-1}(1+qh)\right)X^{[A]}.
   \]
   Removing one unit from column \(j\) gives the ratio \(1+q(|A_j|-1)\), so \(D_{q,e_i}=T_q^{-1}D_{0,e_i}T_q\) for every \(i\). This single invertible map preserves sign and multidegree, proving the degree-5 and degree-6 exclusion. **Only totals 7 and 8 remain**, requiring orders at most 2 and 3, respectively. There the proposed pairing is precisely the induced map \(\ker A_0\to\operatorname{coker}A_0\), \(v\mapsto[A_1v]\). Its rank can be screened without constructing either nullspace: it equals
   \[
   \operatorname{rank}\begin{pmatrix}A_0&0\\A_1&A_0\end{pmatrix}-2\operatorname{rank}A_0.
   \]
   A positive result merits extracting the explicit \(v,w\); zero does not exclude higher-order rank growth.

3. **All-even columns: the second Veronese ring and exact normal forms.** The classical presentation \(\mathbb Q[U,V,W]/(V^2-UW)\) gives the unique column normal form \(U^aV^\epsilon W^b\), \(\epsilon\in\{0,1\}\). It supplies an independent check on the direct matrix: reduce each upstairs image at parameter \(2q\) to this normal form and compare it with the downstairs image at \(q\). The factor of two follows because substitution doubles each column’s Euler degree. At zero, the image span is an ideal, so a classical Gröbner-basis Hilbert-function calculation can certify the exact rank \(r\) independently. At nonzero \(q\), use the **linear span** of the images, not the ideal they generate. A nonzero \((r+1)\)-minor modulo \(65537\) at \(q=1\) would then certify a formal rank jump; a modular rank at zero alone does not certify \(r\).
