REPORT:

Neither `answer_P` nor `answer_notP` is proved. **Pooling cannot turn infeasibility into feasibility once deletion duals cover every head.** In fact, fix *any one* nonzero deletion dual per head. Those fixed rows glue if and only if the graph has any nonzero global dual at all. Paired pruning can therefore improve a certificate’s support, or help when only some heads are available, but not its existence in the full-head problem.

Let \(M\) be the signed-neighbor matrix and \(Y\ge0\) the matrix of chosen rows, with every row nonzero. The only other hypothesis needed is that \(R=YM\) is nonpositive off its diagonal. Write \(\operatorname{Glues}(R)\) for existence of nonzero integral \(c\ge0\) with \(c^\top R\le0\). Clearing denominators and normalizing recovers the rational mass-one formulation.

1. If \(c\) glues \(R\), then \(c^\top Y\) glues \(M\): it is nonnegative, is nonzero because every row of \(Y\) is nonzero, and has residual \(c^\top R\).
2. Suppose \(R\) does not glue. Start with coefficient row \(u_i=e_i^\top\) for each head. Maintain \(u_i\ge0\), \(u_{ii}>0\), and \((u_iR)_j\le0\) for \(j\ne i\). Necessarily \((u_iR)_i>0\), since otherwise \(u_i\) glues. To eliminate column \(p\) from a row \(i\ne p\), replace \(u_i\) by \((u_pR)_p u_i-(u_iR)_p u_p\). The first coefficient is positive and the second nonnegative. The new residual vanishes at \(p\), stays nonpositive off \(i\), and retains zeros in previously eliminated columns other than \(i\). After all columns, the residuals are \(a_i e_i^\top\) with \(a_i>0\). Scaling row \(i\) by \(\prod_{k\ne i}a_k\) gives an integral \(C\ge0\) with positive diagonal and \(CR=dI\), where \(d=\prod_i a_i>0\).
3. Put \(X=CY\). Then \(XM=dI\), hence \(MX=dI\) by square-matrix inversion over \(\mathbb Q\). Every row of \(X\) is nonzero since \(C_{ii}>0\) and \(Y_i\ne0\). Thus **\(x=X\mathbf1\) is a positive integer vector with \(Mx=d\mathbf1\)**. No global dual \(z\) can exist: \(z^\top Mx\le0\) would contradict \(d\sum_i z_i>0\). For a signed-neighbor matrix this \(x\) gives strict weighted gaps at every vertex, so cloning gives a counterexample under the no-glue hypothesis.

Any feasible pool would sum to a global dual, so step 3 rules it out if the fixed rows do not glue. The converse uses the fixed rows and assigns zero mass to all additional operations. The off-diagonal hypothesis applies to both operations: away from the head, incoming first-neighbor entries are unchanged on surviving vertices, and every surviving exact-second witness is still a witness in the original graph.

**Partial-head certificate.** For rows with distinct heads, even a signed dependence on the *head columns alone* suffices. If \(\ell^\top R\) vanishes there, take \(c_i=|\ell_i|\). At head \(i\), compare \(c^\top R\) to \(\ell^\top R\) if \(\ell_i\ge0\), and to \(-\ell^\top R\) otherwise. The diagonal contributions agree; every other contribution can only decrease because its matrix entry is nonpositive. Outside all heads every contribution is nonpositive. In particular, if \(k\) rows of \(Y\) use fewer than \(k\) source vertices, a nonzero rational left-kernel vector of \(Y\) gives these gluing coefficients directly.

**Exact diagnostic and search limits.** On the nine-vertex orbit template in the log, take \(y=e_3+e_4+e_5\), head \(1\). Directly summing the three local signed rows gives the following residuals, before division by three to normalize mass:

| Operation | Local residual |
|---|---|
| None | \(-e_6-e_7-e_8\) |
| Delete \(0\to1\) | \(-e_6-e_7-e_8\) |
| Delete \(3\to1\) | \(-e_1-e_7-e_8\) |
| Delete both arcs | \(-e_7-e_8\) |
| Delete vertex \(1\) | \(-e_7-e_8\) on the surviving columns |

For the pair, the three rows are \(e_4-e_2-e_5\), \(e_2+e_5-e_0-e_3-e_7\), and \(e_0+e_3-e_4-e_8\). The last row loses second neighbor \(1\) only under the joint deletion. Thus the joint effect is real, but this dual is already available without it.

The single-head search examined 15,623 strong graphs. For 47 candidate heads it certified strict separation for the deletion and every singleton pruning; among 50 joint-loss pairs at those heads it found no verified paired glue. The two-head search examined 22,676 strong graphs; in 1,183 comparisons without a verified base mixture it found no verified augmented mixture either. **Those 1,183 misses are not exact infeasibility certificates.** The 30 previously unresolved samples were not supplied as graph encodings, and I did not resolve one of them.

**Lean status.** Turn 4 compiled the integer extraction through `weights_of_no_glue`. Turn 7 also checked `glues_iff_global`, the operation inequalities, and the support certificate. Its one error was in the separate `notP_of_no_glue` wrapper: `simp` did not rewrite the two indicator sums to finset sums. The weighted-gap implication in step 3 is mathematical, not a claim that this wrapper compiled. The central remaining obstacle is not that rewrite: there is neither an oriented graph with certified full-head infeasibility nor a proof that every full-head system glues.

Here is the Lean text of the successful declarations, omitting the failed wrapper:

```lean
namespace PooledGlue

variable {V : Type} [Fintype V]

def residual (R : Matrix V V ℤ) (c : V → ℤ) (j : V) : ℤ :=
  ∑ k, c k * R k j

def Glues (R : Matrix V V ℤ) : Prop :=
  ∃ c : V → ℤ, (∀ k, 0 ≤ c k) ∧ (∃ k, 0 < c k) ∧
    ∀ j, residual R c j ≤ 0

theorem residual_combine (R : Matrix V V ℤ) (a b : ℤ)
    (u v : V → ℤ) (j : V) :
    residual R (fun k => a * u k + b * v k) j =
      a * residual R u j + b * residual R v j := by
  simp only [residual, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem eliminate (R : Matrix V V ℤ) (hoff : ∀ i j, j ≠ i → R i j ≤ 0)
    (hng : ¬ Glues R) (s : Finset V) (i : V) :
    ∃ c : V → ℤ, (∀ k, 0 ≤ c k) ∧ 0 < c i ∧
      (∀ j, j ≠ i → residual R c j ≤ 0) ∧
      (∀ j ∈ s, j ≠ i → residual R c j = 0) := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty =>
    refine ⟨fun k => if k = i then 1 else 0,
      fun k => by by_cases h : k = i <;> simp [h], by simp, ?_, by simp⟩
    intro j hji
    simpa [residual, ite_mul] using hoff i j hji
  | @insert p s hps ih =>
    obtain ⟨u, hu, hui, huo, huz⟩ := ih i
    by_cases hip : i = p
    · subst i
      exact ⟨u, hu, hui, huo, fun j hj hjp =>
        huz j ((Finset.mem_insert.mp hj).resolve_left hjp) hjp⟩
    obtain ⟨v, hv, hvp, hvo, hvz⟩ := ih p
    let a := residual R v p
    let b := -residual R u p
    have ha : 0 < a := by
      by_contra! h
      apply hng
      refine ⟨v, hv, ⟨p, hvp⟩, fun j => ?_⟩
      by_cases hj : j = p
      · simpa [hj, a] using h
      · exact hvo j hj
    have hb : 0 ≤ b := neg_nonneg.mpr (huo p (Ne.symm hip))
    have hz : a * residual R u p + b * residual R v p = 0 := by
      dsimp [a,b]
      ring
    refine ⟨fun k => a * u k + b * v k,
      fun k => add_nonneg (mul_nonneg ha.le (hu k)) (mul_nonneg hb (hv k)),
      add_pos_of_pos_of_nonneg (mul_pos ha hui) (mul_nonneg hb (hv i)), ?_, ?_⟩
    · intro j hji
      rw [residual_combine]
      by_cases hjp : j = p
      · subst j
        exact hz.le
      · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le (huo j hji))
          (mul_nonpos_of_nonneg_of_nonpos hb (hvo j hjp))
    · intro j hj hji
      rw [residual_combine]
      by_cases hjp : j = p
      · subst j
        exact hz
      · have hjs := (Finset.mem_insert.mp hj).resolve_left hjp
        rw [huz j hjs hji, hvz j hjs hjp]
        ring

variable [DecidableEq V]

theorem positive_multiple (R : Matrix V V ℤ)
    (hoff : ∀ i j, j ≠ i → R i j ≤ 0) (hng : ¬ Glues R) :
    ∃ (C : Matrix V V ℤ) (d : ℤ), 0 < d ∧
      (∀ i j, 0 ≤ C i j) ∧ (∀ i, 0 < C i i) ∧ C * R = d • 1 := by
  choose c hc hci ho hz using eliminate R hoff hng Finset.univ
  let a i := residual R (c i) i
  have ha (i : V) : 0 < a i := by
    by_contra! h
    apply hng
    refine ⟨c i, hc i, ⟨i, hci i⟩, fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      exact h
    · exact ho i j hj
  let m i := ∏ k ∈ (Finset.univ : Finset V).erase i, a k
  have hm (i : V) : 0 < m i := Finset.prod_pos fun k _ => ha k
  refine ⟨Matrix.of (fun i j => m i * c i j), ∏ i, a i,
    Finset.prod_pos (fun i _ => ha i),
    fun i j => mul_nonneg (hm i).le (hc i j),
    fun i => mul_pos (hm i) (hci i), ?_⟩
  ext i j
  change (∑ k, (m i * c i k) * R k j) = _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  change m i * residual R (c i) j = _
  by_cases he : j = i
  · subst j
    simpa [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, m, a] using
      Finset.prod_erase_mul Finset.univ a (Finset.mem_univ i)
  · simp [hz i j (Finset.mem_univ j) he, Matrix.smul_apply, Ne.symm he]

theorem scalar_swap {A B : Matrix V V ℤ} {d : ℤ} (hd : 0 < d)
    (h : A * B = d • 1) : B * A = d • 1 := by
  have hh := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hh
  have hA : A.det ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hh
    exact (pow_ne_zero _ hd.ne') hh.symm
  have hc : A * (B * A) = A * (d • 1) := by
    rw [← mul_assoc, h, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  have he : (A.adjugate * A) * (B * A) = (A.adjugate * A) * (d • 1) := by
    simpa only [mul_assoc] using congrArg (fun Z => A.adjugate * Z) hc
  rw [Matrix.adjugate_mul] at he
  simp only [Matrix.smul_mul, one_mul] at he
  ext i j
  apply mul_left_cancel₀ hA
  simpa only [Matrix.smul_apply, smul_eq_mul] using
    congrArg (fun Z : Matrix V V ℤ => Z i j) he

theorem weights_of_no_glue (Y M : Matrix V V ℤ)
    (hY : ∀ i j, 0 ≤ Y i j) (hrow : ∀ i, ∃ j, 0 < Y i j)
    (hoff : ∀ i j, j ≠ i → (Y * M) i j ≤ 0)
    (hng : ¬ Glues (Y * M)) :
    ∃ (x : V → ℤ) (d : ℤ), 0 < d ∧ (∀ i, 0 < x i) ∧
      ∀ i, M.mulVec x i = d := by
  obtain ⟨C,d,hd,hC,hdiag,hCR⟩ := positive_multiple (Y * M) hoff hng
  let X := C * Y
  have hXM : X * M = d • 1 := by simpa only [X, mul_assoc] using hCR
  have hMX := scalar_swap hd hXM
  have hxij (i j : V) : 0 ≤ X i j :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hC i k) (hY k j)
  refine ⟨X.mulVec (fun _ => 1), d, hd, fun i => ?_, fun i => ?_⟩
  · obtain ⟨j,hj⟩ := hrow i
    have hx : 0 < X i j :=
      Finset.sum_pos' (fun k _ => mul_nonneg (hC i k) (hY k j))
        ⟨i, Finset.mem_univ _, mul_pos (hdiag i) hj⟩
    change 0 < ∑ k, X i k * 1
    simpa only [mul_one] using
      (Finset.sum_pos' (fun k _ => hxij i k) ⟨j, Finset.mem_univ _, hx⟩)
  · rw [Matrix.mulVec_mulVec, hMX, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp

theorem glues_iff_global (Y M : Matrix V V ℤ)
    (hY : ∀ i j, 0 ≤ Y i j) (hrow : ∀ i, ∃ j, 0 < Y i j)
    (hoff : ∀ i j, j ≠ i → (Y * M) i j ≤ 0) :
    Glues (Y * M) ↔ Glues M := by
  constructor
  · rintro ⟨c,hc,⟨i,hi⟩,hres⟩
    obtain ⟨j,hj⟩ := hrow i
    let z k := ∑ t, c t * Y t k
    refine ⟨z, fun k => Finset.sum_nonneg fun t _ => mul_nonneg (hc t) (hY t k),
      ⟨j, Finset.sum_pos' (fun t _ => mul_nonneg (hc t) (hY t j))
        ⟨i, Finset.mem_univ _, mul_pos hi hj⟩⟩, fun k => ?_⟩
    calc
      residual M z k = residual (Y * M) c k := by
        simp only [residual, z, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      _ ≤ 0 := hres k
  · rintro ⟨z,hz,⟨i,hi⟩,hres⟩
    by_contra hng
    obtain ⟨x,d,hd,hx,he⟩ := weights_of_no_glue Y M hY hrow hoff hng
    have hgap (k : V) : 0 < ∑ j, M k j * x j := by
      change 0 < M.mulVec x k
      rw [he k]
      exact hd
    have hp : 0 < ∑ k, z k * (∑ j, M k j * x j) :=
      Finset.sum_pos' (fun k _ => mul_nonneg (hz k) (hgap k).le)
        ⟨i, Finset.mem_univ _, mul_pos hi (hgap i)⟩
    apply hp.not_ge
    calc
      _ = ∑ j, residual M z j * x j := by
        simp only [residual, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      _ ≤ 0 := Finset.sum_nonpos fun j _ =>
        mul_nonpos_of_nonpos_of_nonneg (hres j) (hx j).le

theorem surviving_entry {W : Type} [Fintype W] (p : W ↪ V)
    (r : V → V → Prop) (s : W → W → Prop)
    (hsub : ∀ a b, s a b → r (p a) (p b)) (a b : W)
    (hcol : ∀ u, r (p u) (p b) → s u b) :
    Problem.signedNeighbor r (p a) (p b) ≤ Problem.signedNeighbor s a b := by
  classical
  have hf : p b ∈ firstNeighbors r (p a) ↔ b ∈ firstNeighbors s a := by
    simpa [firstNeighbors] using (show r (p a) (p b) ↔ s a b from ⟨hcol a,hsub a b⟩)
  have hs : b ∈ secondNeighbors s a → p b ∈ secondNeighbors r (p a) := by
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨hne,hn,u,hu,hb⟩
    exact ⟨fun he => hne (p.injective he), fun he => hn (hcol a he),
      p u, hsub a u hu, hsub u b hb⟩
  simp only [Problem.signedNeighbor, hf]
  by_cases hb : b ∈ secondNeighbors s a
  · simp [hb, hs hb]
  · by_cases hp : p b ∈ secondNeighbors r (p a) <;> simp [hb,hp]

theorem operation_off {W : Type} [Fintype W] (p : W ↪ V)
    (r : V → V → Prop) (s : W → W → Prop) (h : V)
    (hsub : ∀ a b, s a b → r (p a) (p b))
    (hcover : ∀ j, j ≠ h → ∃ b, p b = j)
    (hkeep : ∀ a b, p b ≠ h → r (p a) (p b) → s a b)
    (y : W → ℤ) (hy : ∀ a, 0 ≤ y a)
    (hlocal : ∀ b, (∑ a, y a * Problem.signedNeighbor s a b) ≤ 0)
    (j : V) (hj : j ≠ h) :
    (∑ a, y a * Problem.signedNeighbor r (p a) j) ≤ 0 := by
  obtain ⟨b,rfl⟩ := hcover j hj
  exact (Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
    (surviving_entry p r s hsub a b (fun u => hkeep u b hj)) (hy a))).trans (hlocal b)

end PooledGlue

namespace PooledSupport

variable {H T V : Type} [Fintype H] [Fintype T] [Fintype V]

omit [Fintype V] in
theorem abs_glues (e : H ↪ V) (R : Matrix H V ℚ)
    (hoff : ∀ i j, j ≠ e i → R i j ≤ 0) (l : H → ℚ)
    (hcancel : ∀ i, (∑ k, l k * R k (e i)) = 0) (j : V) :
    (∑ k, |l k| * R k j) ≤ 0 := by
  classical
  by_cases hj : ∃ i, j = e i
  · obtain ⟨i,rfl⟩ := hj
    by_cases hi : 0 ≤ l i
    · calc
        _ ≤ ∑ k, l k * R k (e i) := by
          apply Finset.sum_le_sum
          intro k _
          by_cases hki : k = i
          · subst k
            rw [abs_of_nonneg hi]
          · exact mul_le_mul_of_nonpos_right (le_abs_self _)
              (hoff k _ fun h => hki (e.injective h.symm))
        _ = 0 := hcancel i
    · calc
        _ ≤ ∑ k, -(l k) * R k (e i) := by
          apply Finset.sum_le_sum
          intro k _
          by_cases hki : k = i
          · subst k
            rw [abs_of_nonpos (le_of_lt (lt_of_not_ge hi))]
          · exact mul_le_mul_of_nonpos_right (neg_le_abs _)
              (hoff k _ fun h => hki (e.injective h.symm))
        _ = 0 := by simp only [neg_mul, Finset.sum_neg_distrib, hcancel i, neg_zero]
  · exact Finset.sum_nonpos fun k _ =>
      mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (hoff k j fun h => hj ⟨k,h⟩)

theorem small_support_glues (e : H ↪ V) (Y : Matrix H T ℚ) (M : Matrix T V ℚ)
    (hoff : ∀ i j, j ≠ e i → (Y * M) i j ≤ 0)
    (hsize : Fintype.card T < Fintype.card H) :
    ∃ c : H → ℚ, (∀ i, 0 ≤ c i) ∧ (∃ i, 0 < c i) ∧
      ∀ j, (∑ i, c i * (Y * M) i j) ≤ 0 := by
  classical
  let f := Matrix.vecMulLinear Y
  have hn : ¬ Function.Injective f := by
    intro hi
    have hfr : Module.finrank ℚ (H → ℚ) ≤ Module.finrank ℚ (T → ℚ) :=
      LinearMap.finrank_le_finrank_of_injective hi
    exact hsize.not_ge (by simpa using hfr)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨u,v,he,huv⟩ := hn
  let l := u - v
  have hl : Matrix.vecMul l Y = 0 := by
    change f (u - v) = 0
    rw [map_sub, he, sub_self]
  have h0 : ∃ i, l i ≠ 0 := by
    by_contra! h
    exact huv (funext fun i => sub_eq_zero.mp (h i))
  have hz : Matrix.vecMul l (Y * M) = 0 := by
    rw [← Matrix.vecMul_vecMul, hl]
    simp
  obtain ⟨i,hi⟩ := h0
  exact ⟨fun k => |l k|, fun k => abs_nonneg _, ⟨i, abs_pos.mpr hi⟩,
    abs_glues e (Y*M) hoff l (fun k => congrFun hz (e k))⟩

end PooledSupport
```
