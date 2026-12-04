REPORT:

Neither `answer_P` nor `answer_notP` is proved. The bordering construction **does work for \(p(y,z)=z e_2(y)+e_3(y)\) on four \(y\)-variables**. It gives a symmetric \(33\times33\) pencil \(L\). Two results compiled without `sorry`: its exact polynomial determinant, and the fact that its extra determinant factor does not change the cone, even where the derivative pencil is singular.

Write \(a=e_2(y)\), \(b=e_3(y)\), \(s=\sum_i y_i\), and \(e=\mathbf1\). The checked identities are
\[
\det L=12p(2a)^{15},\qquad
\Lambda(a^n p,e)=\Lambda(p,e)\quad\text{for every }n\in\mathbb N.
\]

**Why the extra factor does not cut the cone.** Fix \(x=(y,z)\in\Lambda(p,e)\). For \(t>0\), \(p(x+te)\ne0\): otherwise homogeneity makes \(-t\) a forbidden root of \(p_{e,x}\). This value is positive for large \(t\), when all coordinates are positive, so by continuity it is positive for every \(t>0\).

Set \(\mu=s/4\) and \(r=\sqrt{\sum_i(y_i-\mu)^2/12}\). Expansion gives
\[
a(y+t\mathbf1)=6(t+\mu-r)(t+\mu+r).
\]
If \(r>\mu\), take \(t=r-\mu>0\) and \(Y=y+t\mathbf1\). Then \(a(Y)=0\) and \(S=\sum_iY_i=4r\ge0\). Since \(S^2-\sum_iY_i^2=2a(Y)=0\), each \(Y_i\le S\). Consequently
\[
3b(Y)=S a(Y)-\sum_iY_i^2(S-Y_i)\le0.
\]
But \(p(x+te)=(z+t)a(Y)+b(Y)=b(Y)\), contradicting strict positivity. Thus \(\mu\ge r\), and both roots \(\mu\pm r\) of \(a(t\mathbf1-y)\) are real and nonnegative. This proves \(\Lambda(p,e)\subseteq\Lambda(a,e)\); taking roots of a product gives the claimed equality for every \(n\). Nothing in this argument divides by \(a(y)\).

**The pencil and the PSD conclusion.** Use the doubling operation \(D(h,M)=\left[\begin{smallmatrix}hI&M\\M&-hI\end{smallmatrix}\right]\). For each \(i\), put \(y_i\) first in an ordering \((u,v,w,q)\) of the coordinates and form
\[
G_i=D(u,D(v,D(w,[q]))),\qquad C_i=sI+G_i.
\]
Squaring each double gives \(G_i^2=(\sum_j y_j^2)I\). For the first standard basis vector \(k\), \(k^\top G_i k=y_i\). Hence \(C_i(sI-G_i)=2aI\), and for \(a\ne0\),
\[
k^\top C_i^{-1}k=(s-y_i)/(2a).
\]
Use diagonal blocks \(C_1,\dots,C_4\), one scalar corner \(6z+2s\), and border vectors \(2y_i k\). The scalar Schur complement is
\[
6z+2s-\sum_i \frac{(2y_i)^2(s-y_i)}{2a}
=6(z+b/a).
\]
Each block determinant is \((2a)^4\). The Lean calculation performs the elimination over the polynomial ring, so the resulting determinant identity also holds at \(a=0\).

At \(e\), each \(G_i\) is symmetric with square \(4I\), so \(C_i=4I+G_i\succeq2I\). The scalar Schur complement there is \(6p(e)/a(e)=10>0\). Thus \(L(e)\) is positive definite. By linearity, the roots of \(\det L(te-x)\) are exactly the eigenvalues of \(L(e)^{-1/2}L(x)L(e)^{-1/2}\). They are all nonnegative exactly when \(L(x)\succeq0\). Combining this with the two checked identities gives the PSD representation for this benchmark without inverting any block at \(x\). This last eigenvalue argument was not packaged as a Lean `IsSpectrahedral` theorem.

The principal compiled Lean proofs, with their helper definitions and lemmas as in Turns 4 and 7, were:

```lean
namespace BorderCone

theorem derivative_power_no_cut (n : ℕ) :
    hyperbolicityCone (A ^ n * F) (fun _ => 1) = hyperbolicityCone F (fun _ => 1) := by
  ext x
  let h := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 5 => Polynomial.C (1 : ℝ) * Polynomial.X - Polynomial.C (x i))
  have he (t : ℂ) : Polynomial.aeval t (linePolynomial (A^n*F) (fun _ => 1) x) =
      (Polynomial.aeval t (linePolynomial A (fun _ => 1) x))^n *
        Polynomial.aeval t (linePolynomial F (fun _ => 1) x) := by
    change Polynomial.aeval t (h (A^n*F)) = (Polynomial.aeval t (h A))^n * Polynomial.aeval t (h F)
    simp only [map_mul, map_pow]
  constructor
  · intro hx t ht
    apply hx t
    rw [he, ht, mul_zero]
  · intro hx t ht
    rw [he] at ht
    rcases mul_eq_zero.mp ht with ha | hf
    · exact cone_F_subset_A hx t (eq_zero_of_pow_eq_zero ha)
    · exact hx t hf

end BorderCone

namespace BorderElim

theorem universal_det :
    (pencil (Y 0) (Y 1) (Y 2) (Y 3) (Y 4)).det =
      12 * (Y 4*a (Y 0) (Y 1) (Y 2) (Y 3)+b (Y 0) (Y 1) (Y 2) (Y 3)) *
        (2*a (Y 0) (Y 1) (Y 2) (Y 3))^15 := by
  apply pencil_det <;> intro h <;>
    have h' := congrArg (MvPolynomial.eval (fun _ : Fin 5 => (1:ℝ))) h <;>
    norm_num [s, a, Y] at h'

end BorderElim
```

The remaining obstacle is **existence of a bordering certificate for other polynomials**. The determinant elimination is reusable, but here the certificate depends on the specific identity \(sa-3b=\sum_i y_i^2(s-y_i)\). No argument established an analogous certificate for arbitrary multiaffine stable cubics, and failure to find one for a chosen derivative pencil would not rule out a different pencil.
