I don’t know a pre-paper counterexample at formal \(q\). The most useful classical construction here is for the third test: polarization of the \(G(m,4)\) discriminant gives explicit classical vectors whose coefficients can be checked on a proposed cycle, without solving the full classical stack.

1. **\(G(65538,6)\): rational Steenrod operators and the Artin basis.** Hivert and Thiéry’s *Deformation of symmetric functions and the rational Steenrod algebra* is the relevant one-set precedent. In the dual of the compressed divided-power basis, the transpose of order \(km\) is exactly
   \[
   U_k=\sum_j z_j^k(1+qr_j+qm\,z_j\partial_{z_j}).
   \]
   Thus \([U_i,U_k]=qm(k-i)U_{i+k}\), even with unequal residues. This justifies using orders \(1,2\) at the proposed modular point, but **not** at zero. At zero the full images generate the power-sum ideal, and the classical Artin basis gives the degree-seven quotient dimension \([z^7]\prod_{i=1}^6(1+\cdots+z^{i-1})=101\). For the modular certificate, reduce the **integer entries of the compressed matrix**, not the factorial denominators of the characteristic-zero basis. I don’t know a result from the rational Steenrod literature that settles the unequal-shift rank.

2. **\(S_7\): bideterminant straightening and Schur characters.** Classical bideterminant theory identifies the translation-invariant highest-weight source as \(S_{(3,2,2)}(V)\), where \(V\) is the six-dimensional standard representation. This gives an independent check *after* swap projection: the two source dimensions must be **112** for \((-,+,+)\) and **92** for \((-,-,+)\). Indeed, on a product of \(k=0,1,2,3\) of the swaps, the trace is \(s_{(3,2,2)}(1^{6-k},(-1)^k)=840,80,24,0\), respectively, by Jacobi–Trudi. Averaging against the two sign characters gives the stated dimensions. The column-total rescaling commutes with the swaps, so these checks apply at both parameters. They are source dimensions, not harmonic dimensions.

3. **\(G(m,4)\): Steinberg’s discriminant and classical polarization.** Start with \(\Delta_m=\det(x_j^{im-1})_{i,j=1}^4\) and put \(E_k=\sum_j y_j\partial_{x_j}^k\). For \(k\equiv1\pmod m\), \(E_k\) preserves classical diagonal harmonics: \([D_{(a,b)},E_k]=bD_{(a+k,b-1)}\) for \(b>0\), and the commutator is zero for \(b=0\). It also preserves alternation and every column residue. Thus at compressed level \(s=4,5,6\) and balanced \(y\)-degree \(v\), an explicit classical vector to try is
   \[
   E_1^{\,v-1}E_{1+(6-s)m}\Delta_m.
   \]
   At \(s=4\), also try \(E_1^{\,v-2}E_{m+1}^2\Delta_m\). A nonzero divided-power coefficient on an inconsistent cycle supplies the requested normalization by division by that coefficient. The \(s=6\) vector is instead a **control**: lowering any exponent of \(\Delta_m\) by a positive multiple of \(m\) either kills the term or duplicates another determinant exponent, even with the \(q\)-weight, and ordinary polarization \(E_1\) preserves this harmonicity.

These constructions give exact checks and candidate witnesses, but no rank-jump minor or inconsistent cycle with a nonzero classical coordinate. They do not decide the conjecture.
