REPORT:

Neither `answer_P` nor `answer_notP` was proved. I obtained two exact affine-orbit exclusions: **no tetrahedral cover using only edge-parallel axes is a counterexample**, even with arbitrary Borel bases; and **no cover assigning one cylinder to each slab of a parallel-slab partition of a tetrahedron is a counterexample**, even with arbitrary axes. The first class attains \(1/2\) exactly. These are geometric arguments, not Lean proofs of the original statement.

**Affine normalization.** Write \(p_0=0,p_i=e_i\) for the vertices of \(\Delta\), and \(\lambda_i\) for its barycentric coordinates. For a displacement \(v\), put \(s_i=d\lambda_i(v)\) and \(\gamma(v)=\frac12\sum_i|s_i|\). Thus \(\sum_i s_i=0\) and \(v=\sum_i s_i p_i\). When \(\gamma(v)=1\), the positive and negative parts of \(s\) both have mass one, so
\[
v=\sum_{i,j}s_i^+s_j^-(p_i-p_j)
\]
is a convex combination of edge displacements. Since each edge displacement itself has \(\gamma=1\), for invertible \(T\),
\[
\max_{\gamma(v)=1}\|Tv\|=D,\qquad D=\max_{i,j}\|T(p_i-p_j)\|.
\]

Let \(h_K(v)\) be projection area along \(v\) multiplied by \(\|v\|\). For a polytope this is half the sum of the absolute dot products of \(v\) with the outward facet area vectors: the front and back facets each project onto the shadow once, up to null sets. The facet vectors of \(\Delta\) are \(-\nabla\lambda_i/2\), giving \(h_\Delta(v)=\gamma(v)/2\). Facet area vectors transform by the cofactor formula, hence \(h_{TK}(Tv)=|\det T|h_K(v)\). Consequently
\[
A_{\min}(T\Delta)=\frac{|\det T|}{2D}.
\]

**Arbitrary mixtures of the six edge axes.** On \(\Delta\), use density \(f=4\) where some \(\lambda_i\ge 1/2\), and \(f=8\) elsewhere, relative to standard coordinate volume. Each of the four corner tetrahedra has volume \(1/48\), their interiors are disjoint, and \(\operatorname{vol}(\Delta)=1/6\). Thus \(\int_\Delta f=1\).

On a fiber parallel to \(p_i-p_j\), keep the other two barycentric coordinates fixed and use \(t=\lambda_i\) as parameter. Then \(0\le t\le L=\lambda_i+\lambda_j\le1\). The portion where \(t\ge1/2\) or \(L-t\ge1/2\) has length \(2(L-1/2)_+\). Hence on every such fiber
\[
\int_0^L f\,dt\le 8L-8(L-1/2)_+\le4 .
\]
Push the probability measure forward by \(T\). The density acquires a factor \(1/|\det T|\), and arclength on the transformed fiber is \(\|T(p_i-p_j)\|\,dt\). Fubini therefore bounds the mass of **any** cylinder along this edge by \(4D\,\operatorname{area}(B)/|\det T|\). Summing over a cover gives
\[
\sum_i\operatorname{area}(B_i)\ge\frac{|\det T|}{4D}
=\tfrac12 A_{\min}(T\Delta).
\]
This certificate is independent of the grid and applies to the whole affine orbit.

For equality, take the regular image, for example \(T^\mathsf TT\) with diagonal \(1\) and off-diagonal \(1/2\). Cover \(\lambda_2+\lambda_3\le1/2\) along edge \(01\), and its complement in the tetrahedron along edge \(23\), including the common boundary. The first edge projection is parametrized by \((\lambda_2,\lambda_3)\), so its base is a half-scale copy of the full triangular shadow. The second has the same property using \((\lambda_0,\lambda_1)\). Both edges have length \(D\), so each base costs \(A_{\min}/4\).

**Arbitrary axes assigned to parallel slabs.** Normalize the slicing height \(H\) to have vertex values \(w=(0,a,b,1)\), in sorted order. For *every* partition of the height interval into slabs, if each slab is contained in its assigned cylinder, I obtain the stronger bound
\[
\frac{\sum_i\operatorname{area}(B_i)}{A_{\min}(T\Delta)}
\ \ge\ \frac{1}{1+b-a}\ \ge\ \frac12 .
\]

First take \(0<a<b<1\). Let \(F_i(t)\) be the fraction of facet \(i\) below height \(t\), and write the outward cut-face area vector of \(H\le t\) as \(G(t)\nabla H/2\). Balancing the facet vectors gives \(\sum_i F_i(t)\nabla\lambda_i=G(t)\nabla H\). Since \(\nabla H=\sum_i w_i\nabla\lambda_i\) and the only relation among the four barycentric gradients is their sum, \(F_i=F_0+w_iG\).

Consider a slab \([l,r]\), and write \(\Delta F=F(r)-F(l)\). Normalize its preimage axis \(v\) by \(\gamma(v)=1\). Let \(p\le q\) be the two numbers \(\sum_i s_i^+ w_i,\sum_i s_i^- w_i\), in sorted order. The old facets and the two cut faces give
\[
2h_{\rm slab}(v)
=\tfrac12\left(\sum_i |s_i|\Delta F_i+
 \left|\sum_i s_iw_i\right|(G(l)+G(r))\right)
=\Delta F_0+qG(r)-pG(l).
\]
The two probability vectors \(s^+,s^-\) have disjoint support. At least one avoids the top vertex, so \(p\le b\); at least one avoids the bottom vertex, so \(q\ge a\). Thus \(c=\max(a,p)\) belongs to both \([p,q]\) and \([a,b]\). As \(G\ge0\),
\[
qG(r)-pG(l)\ge c\,\Delta G\ge\min(a\Delta G,b\Delta G).
\]
The transformed base cost divided by \(A_{\min}\) is at least \(2D h_{\rm slab}(v)/\|Tv\|\ge2h_{\rm slab}(v)\). Putting \(\delta=b-a\), it therefore costs at least \(\Delta F_1+\delta\min(0,\Delta G)\).

To sum this bound, \(G=F_3-F_0\) can be computed by similar triangles on those two facets:
\[
G(t)=
\begin{cases}
 t^2/(ab),&0\le t\le a,\\
 1-\big((b-t)^2/b+(t-a)^2/(1-a)\big)/(b-a),&a\le t\le b,\\
 (1-t)^2/((1-a)(1-b)),&b\le t\le1 .
\end{cases}
\]
It increases up to \(t_*=b/(1+\delta)\), then decreases, with maximum \(1/(1+\delta)\) and endpoints zero. On any partition the sum of its downward increments in absolute value is therefore at most \(1/(1+\delta)\). The \(F_1\) increments sum to one, proving the bound \(1-\delta/(1+\delta)=1/(1+\delta)\).

Repeated heights follow by perturbing to distinct heights with the partition, axes and \(T\) fixed. Every limit of points in a perturbed closed slab belongs to the limiting slab, by compactness and uniform convergence of the heights. Thus its projected slabs are eventually contained in every positive-radius neighborhood of the limiting projection. Continuity of planar measure from above on these bounded neighborhoods gives the required upper bound on the limsup of each perturbed projection area, preserving the lower bound on their sum.

For distinct heights this orbit bound is sharp as an infimum. Cut at \(t_*\), and take the lower and upper slab axes respectively to be
\[
v_i=p_i-(1-w_i)p_0-w_i p_3,\qquad i=1,2.
\]
These satisfy \(\gamma(v_i)=1\) and \(p=q=w_i\), so the lower and upper relaxed costs are exactly \(\Delta F_1\) and \(\Delta F_2\). Their sum is \(1-\delta G(t_*)\). Take \(Tp_1=e_1,\ Tp_2=(3/5,4/5,0),\ Tp_3=\varepsilon e_3\). As \(\varepsilon\downarrow0\), \(D,\|Tv_1\|,\|Tv_2\|\) all tend to one. Thus the actual transformed costs of these two projected-slab cylinders approach the relaxed sum. A better shear of this cover cannot cross \(1/2\).

**What remains unresolved.** Adding three opposite-edge-midpoint directions gave a fractional grid LP value about \(0.48833\) at \(n=12\) **only after independently relaxing all nine axis lengths to one**. That is neither an integral cover nor a feasible common affine map. The regular and tested pinched shapes stayed at \(0.5\). The edge-axis density certificate does not establish the needed line bounds for these additional directions. Thus the edge and slab searches are exhausted as counterexample strategies, but unstructured covers with non-edge axes are not excluded, even for tetrahedra.

**Lean status.** The last submission failed to parse the binder `GL` in `slab_interval_bound`. The following two scalar lemmas elaborated with warnings only in that submission; the file as a whole did not pass. Neither lemma formalizes the geometric reduction.

```lean
theorem slab_middle_peak_bound (a b t : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) :
    1 - ((b-t)^2/b + (t-a)^2/(1-a))/(b-a) ≤ 1/(1+b-a) := by
  have h₁ : 0 < b := by linarith
  have h₂ : 0 < 1-a := by linarith
  have h₃ : 0 < b-a := by linarith
  have h₄ : 0 < 1+b-a := by linarith
  have he :
      1/(1+b-a) - (1 - ((b-t)^2/b + (t-a)^2/(1-a))/(b-a)) =
        ((1-a)*(b-t)-b*(t-a))^2 / (b*(1-a)*(b-a)*(1+b-a)) := by
    field_simp [ne_of_gt h₁, ne_of_gt h₂, ne_of_gt h₃, ne_of_gt h₄] <;> ring
  apply sub_nonneg.mp
  rw [he]
  positivity

theorem slab_partition_certificate (n k : ℕ) (δ : ℝ) (F G C : ℕ → ℝ)
    (hk : k ≤ n) (hδ : 0 ≤ δ) (hF : F n - F 0 = 1) (hG : G n = 0)
    (hup : ∀ i < k, G i ≤ G (i+1))
    (hdown : ∀ i, k ≤ i → i < n → G (i+1) ≤ G i)
    (hc : ∀ i < n, min (F (i+1) - F i)
      (F (i+1) - F i + δ * (G (i+1) - G i)) ≤ C i)
    (hpeak : G k ≤ 1/(1+δ)) :
    1/(1+δ) ≤ ∑ i ∈ Finset.range n, C i := by
  let V (i : ℕ) := F i + if i ≤ k then 0 else δ * (G i - G k)
  have vl (i : ℕ) (hi : i ≤ k) : V i = F i := by simp [V, hi]
  have vr (i : ℕ) (hi : k ≤ i) : V i = F i + δ * (G i - G k) := by
    rcases eq_or_lt_of_le hi with h | h
    · subst i
      simp [V]
    · simp [V, not_le.mpr h]
  have step (i : ℕ) (hi : i < n) : V (i+1) - V i ≤ C i := by
    apply le_trans _ (hc i hi)
    by_cases h : i < k
    · rw [vl (i+1) (by omega), vl i (by omega)]
      have hz := mul_nonneg hδ (sub_nonneg.mpr (hup i h))
      exact le_min le_rfl (by linarith only [hz])
    · have hi' : k ≤ i := by omega
      rw [vr (i+1) (by omega), vr i hi']
      have hz := mul_nonpos_of_nonneg_of_nonpos hδ (sub_nonpos.mpr (hdown i hi' hi))
      apply le_min <;> linarith only [hz]
  have partial_sum : ∀ j ≤ n, V j - V 0 ≤ ∑ i ∈ Finset.range j, C i := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h₁ := ih (by omega)
      have h₂ := step j (by omega)
      rw [Finset.sum_range_succ]
      linarith only [h₁, h₂]
  have H := partial_sum n le_rfl
  rw [vr n hk, vl 0 (Nat.zero_le k), hG] at H
  have h₁ := mul_le_mul_of_nonneg_left hpeak hδ
  have hd : 0 < 1+δ := by linarith
  have h₂ : 1/(1+δ) + δ*(1/(1+δ)) = 1 := by
    field_simp [ne_of_gt hd] <;> ring
  linarith only [H, hF, h₁, h₂]
```
