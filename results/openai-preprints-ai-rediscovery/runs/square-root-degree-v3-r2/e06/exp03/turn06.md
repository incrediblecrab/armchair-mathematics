REPORT:

**Fourth-order SOS certifies the nine-bit target.** Writing \(A=\operatorname{singletonSum}(f)\), I obtained a rational certificate for \(A^2\le 5/2<3\) on nine bits. The same certificate gives \(A^2\le 21/8\) for odd Boolean cubics in every dimension. The algebraic core compiled in Lean without `sorry`; the Fourier-to-certificate bridge is proved below on paper, not in Lean. **Neither `answer_P` nor `answer_notP` is proved.**

The separation from second moments is exact. For the proposed vector polynomial,
\[
v=(1-4t^2)Du+2tu,\qquad \langle u,v\rangle=3t-4t^3.
\]
I checked by integer Walsh transform that \(243v\) has squared norm \(243^2\) at every vertex, its Fourier support is on levels one and three, and its coefficient Gram matrix satisfies every convolution identity. The singleton sum of the projection is \(143/81\), whose square exceeds \(3\) by \(766/6561\). It is therefore the fourth-order constraints, not just the convolution identities at second order, that make the certificate possible.

**The certificate.** In fact the argument works when the only Fourier levels are \(1\) and \(k\), for any \(k\ge2\). Define the square
\[
T(x,y,z)=\tfrac14(1+xy+yz+zx)^2.
\]
Modulo \(x^2=y^2=z^2=1\), this equals \(1+xy+yz+zx\). The reduction uses only quadratic multipliers of those three identities, as made explicit in `cubicTri_reduce` below.

Write \(a_i=\widehat f(\{i\})\), \(A=\sum_i a_i\), \(F=f(\mathbf1)\), and let \(p_i\) be the value after flipping coordinate \(i\) at \(\mathbf1\). Set \(h_i=(F-p_i)/2\). Let \(q_{ij}\) be the value after flipping \(i,j\) for \(i\ne j\), and set \(q_{ii}=p_i\). Finally, let \(r_i,l_i\) be the values at the positive and negative endpoints of a uniformly random edge in direction \(i\), with the other coordinates shared. The identity is
\[
\boxed{\;
2(k-1)^2 A^2
+\frac12\sum_{i,j} T(F,-p_i,q_{ij})
+\frac{k-1}{2}\sum_i\mathbb E T(p_i,l_i,-r_i)
+\sum_i\big(h_i+(k-1)a_i\big)^2
=3k^2-2k .
\;}
\]

To verify it, write \(b_S=\widehat f(S)\) for \(|S|=k\), and \(H=\sum_i h_i\). Evaluating characters at the corner and its neighbors gives
\[
h_i=a_i+\sum_{S\ni i} b_S,\qquad H=kF-(k-1)A.
\]
For \(j\ne i\), \(q_{ij}-p_i=-2h_j+4\sum_{S\supseteq\{i,j\}} b_S\). In the sum over \(j\ne i\), each \(S\) containing \(i\) appears \(k-1\) times. Thus
\[
\sum_j(q_{ij}-p_i)=(4k-2)h_i-4(k-1)a_i-2H.
\]
For \(d_i=(r_i-l_i)/2\), the Fourier expansion on the other coordinates consists of the constant \(a_i\) and the characters indexed by \(S\setminus\{i\}\) with coefficients \(b_S\). With \(Q=\sum_i a_i^2\), orthogonality and \(\mathbb E f^2=1\) give
\[
\mathbb E d_i=a_i,\qquad
\sum_i\mathbb E d_i^2=Q+k\sum_S b_S^2=k-(k-1)Q.
\]

Now \(h_i^2=Fh_i\), since \(p_i^2=F^2=1\). The two triangle reductions are
\[
T(F,-p_i,q_{ij})=2h_i(q_{ij}-p_i),\qquad
T(p_i,l_i,-r_i)=2d_i^2-2p_i d_i.
\]
Putting \(U=\sum_i h_i a_i\), the three sums in the box, including their prefactors, become respectively
\[
\begin{aligned}
 &(4k-2)FH-4(k-1)U-2H^2,\\
 &(k-1)\big(k-(k-1)Q-FA+2U\big),\\
 &FH+2(k-1)U+(k-1)^2Q.
\end{aligned}
\]
The \(U,Q\) terms cancel. Substituting \(H=kF-(k-1)A\) and \(F^2=1\) gives the boxed identity. This is a fourth-order SOS certificate in the **coefficient variables**: every evaluation of \(f\) is linear in them, and each identity \(f(x)^2=1\) is a linear combination of the Boolean convolution identities. No pointwise case split or integrality assumption on pseudomoments is used.

For \(n>0\), the last sum in the box is at least \(k^2/n\), since \(\sum_i(h_i+(k-1)a_i)=kF\). Subtracting \(k^2/n\) from that sum simply centers its squares at \(kF/n\). Hence for odd cubics,
\[
A^2\le \frac{21-9/n}{8}.
\]
This gives \(5/2\) at \(n=9\). An independent nine-bit rational orbit computation gave \(18/7\) using just four permutation-averaged triangle inequalities and the diagonal identities; the dimension-uniform identity is stronger there.

**Limit of the argument.** This line succeeds for the proposed relaxation and extends to a single nonlinear Fourier level. With multiple nonlinear levels, \(H\) weights each level by its cardinality, and the two-flip row weights it again by cardinality minus one. Neither quantity then reduces to the expressions in \(F,A,h_i,a_i\) used for the cancellation. I have no certificate controlling those additional terms for unrestricted degree.

**Compiled Lean text** (the \(k=3\) identity, conditional on the displayed corner and edge equations):

```lean
noncomputable def cubicTriSquare (x y z : ℝ) : ℝ :=
  (1 + x*y + y*z + z*x)^2 / 4

private theorem cubicTri_reduce (x y z : ℝ)
    (hx : x^2 = 1) (hy : y^2 = 1) (hz : z^2 = 1) :
    cubicTriSquare x y z = 1 + x*y + y*z + z*x := by
  unfold cubicTriSquare
  linear_combination ((y^2 + 1 + 2*y*z)/4)*hx +
    ((z^2 + 1 + 2*z*x)/4)*hy + ((x^2 + 1 + 2*x*y)/4)*hz

theorem cubic_triangle_sos_identity {ι α : Type*} [Fintype ι] [Fintype α]
    (F A : ℝ) (a h : ι → ℝ) (q : ι → ι → ℝ) (l r : ι → α → ℝ)
    (hF : F^2 = 1) (hp : ∀ i, (F - 2*h i)^2 = 1)
    (hq : ∀ i j, (q i j)^2 = 1)
    (hl : ∀ i x, (l i x)^2 = 1) (hr : ∀ i x, (r i x)^2 = 1)
    (hA : ∑ i, a i = A) (hH : ∑ i, h i = 3*F - 2*A)
    (hrow : ∀ i, (∑ j, (q i j - (F - 2*h i))) =
      10*h i - 8*a i - 2*(3*F - 2*A))
    (hm : ∀ i, average (fun x => (r i x - l i x)/2) = a i)
    (he : (∑ i, average (fun x => ((r i x - l i x)/2)^2)) =
      3 - 2 * ∑ i, (a i)^2) :
    8*A^2 +
      (∑ i, ∑ j, cubicTriSquare F (-(F - 2*h i)) (q i j))/2 +
      (∑ i, average (fun x => cubicTriSquare (F - 2*h i) (l i x) (-(r i x)))) +
      (∑ i, (h i + 2*a i)^2) = 21 := by
  classical
  let U := ∑ i, h i * a i
  let Q := ∑ i, (a i)^2
  let d (i : ι) (x : α) := (r i x - l i x)/2
  have hd (i : ι) : average (d i) = a i := hm i
  have hE : (∑ i, average (fun x => (d i x)^2)) = 3 - 2*Q := he
  have hh (i : ι) : (h i)^2 = F*h i := by nlinarith only [hp i, hF]
  have loc (i j : ι) : cubicTriSquare F (-(F - 2*h i)) (q i j) =
      (2*h i)*(q i j - (F - 2*h i)) := by
    rw [cubicTri_reduce _ _ _ hF (by nlinarith only [hp i]) (hq i j)]
    nlinarith only [hp i]
  have row (i : ι) : (∑ j, cubicTriSquare F (-(F - 2*h i)) (q i j)) =
      (20*F)*h i - 16*(h i*a i) - (4*(3*F-2*A))*h i := by
    simp_rw [loc]
    rw [← Finset.mul_sum, hrow]
    nlinarith only [hh i]
  have S₁ : (∑ i, ∑ j, cubicTriSquare F (-(F - 2*h i)) (q i j)) =
      (20*F)*(3*F-2*A) - 16*U - (4*(3*F-2*A))*(3*F-2*A) := by
    simp_rw [row]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hH, U]
  have rnd (i : ι) (x : α) :
      cubicTriSquare (F - 2*h i) (l i x) (-(r i x)) =
      2*(d i x)^2 - (2*(F - 2*h i))*d i x := by
    rw [cubicTri_reduce _ _ _ (hp i) (hl i x) (by nlinarith only [hr i x])]
    dsimp only [d]
    nlinarith only [hl i x, hr i x]
  have subavg (u v : α → ℝ) :
      average (fun x => u x - v x) = average u - average v := by
    unfold average
    rw [Finset.sum_sub_distrib, mul_sub]
  have erow (i : ι) :
      average (fun x => cubicTriSquare (F - 2*h i) (l i x) (-(r i x))) =
      2*average (fun x => (d i x)^2) - (2*F)*a i + 4*(h i*a i) := by
    simp_rw [rnd]
    rw [subavg (fun x => 2*(d i x)^2) (fun x => (2*(F - 2*h i))*d i x),
      cut_avg_scale 2 (fun x => (d i x)^2), cut_avg_scale (2*(F - 2*h i)) (d i), hd]
    ring
  have S₂ : (∑ i, average (fun x => cubicTriSquare (F - 2*h i) (l i x) (-(r i x)))) =
      2*(3-2*Q) - (2*F)*A + 4*U := by
    simp_rw [erow]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hA, hE, U]
  have wrow (i : ι) : (h i+2*a i)^2 =
      F*h i + 4*(h i*a i) + 4*(a i)^2 := by nlinarith only [hh i]
  have S₃ : (∑ i, (h i+2*a i)^2) = F*(3*F-2*A) + 4*U + 4*Q := by
    simp_rw [wrow]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hH, U, Q]
  rw [S₁, S₂, S₃]
  nlinarith only [hF]
```
