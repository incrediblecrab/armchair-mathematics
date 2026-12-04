```lean
namespace BlockerResidual

open scoped BigOperators

noncomputable def potential (d : ℝ) : ℝ :=
  Real.log (Real.exp 2 + d) / (Real.exp 2 + d)

noncomputable def price (d : ℝ) : ℝ :=
  (Real.log (Real.exp 2 + d) - 1) / (Real.exp 2 + d)^2

private theorem supporting_line {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) :
    potential s + price s * (s-d) ≤ potential d := by
  let x := Real.exp 2 + s
  let y := Real.exp 2 + d
  have hx : 0 < x := add_pos_of_pos_of_nonneg (Real.exp_pos _) hs
  have hy : 0 < y := add_pos_of_pos_of_nonneg (Real.exp_pos _) hd
  have lx : 2 ≤ Real.log x := calc
    (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp _).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right hs)
  have ly : 2 ≤ Real.log y := calc
    (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp _).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right hd)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hlog
  have hh : (Real.log x - Real.log y + 1)*y ≤ x :=
    (le_div_iff₀ hy).mp (by linarith)
  change Real.log x / x + (Real.log x - 1)/x^2 * (s-d) ≤ Real.log y / y
  rw [show s-d = x-y by dsimp [x,y]; ring]
  apply sub_nonneg.mp
  by_cases h : y ≤ x
  · have he :
        Real.log y / y - (Real.log x / x + (Real.log x - 1)/x^2 * (x-y)) =
          ((2*x-y)*((x-y)-y*(Real.log x-Real.log y)) +
            (Real.log y-2)*(x-y)^2)/(x^2*y) := by
        field_simp [hx.ne', hy.ne'] <;> ring
    rw [he]
    exact div_nonneg (add_nonneg
      (mul_nonneg (by linarith) (by nlinarith only [hh]))
      (mul_nonneg (sub_nonneg.mpr ly) (sq_nonneg _))) (by positivity)
  · have he :
        Real.log y / y - (Real.log x / x + (Real.log x - 1)/x^2 * (x-y)) =
          (x^2*((Real.log y-Real.log x-1)*y+x) +
            (y-x)^2*((Real.log x-1)*y-x))/(x^2*y^2) := by
        field_simp [hx.ne', hy.ne'] <;> ring
    rw [he]
    have hn : 0 ≤ (Real.log x-1)*y-x := by
      nlinarith only [lt_of_not_ge h, mul_nonneg (sub_nonneg.mpr lx) hy.le]
    exact div_nonneg (add_nonneg
      (mul_nonneg (sq_nonneg _) (by nlinarith only [hh]))
      (mul_nonneg (sq_nonneg _) hn)) (by positivity)

private def MA {L : Type} [DecidableEq L] (F : (L → ℝ) → ℝ) : Prop :=
  ∀ p i, F p = p i * F (Function.update p i 1) + (1-p i) * F (Function.update p i 0)

private theorem ma_add {L : Type} [DecidableEq L] {F H : (L → ℝ) → ℝ}
    (hf : MA F) (hh : MA H) : MA (fun p => F p + H p) := by
  intro p i
  dsimp only
  nlinarith only [hf p i, hh p i]

private theorem ma_scale {L : Type} [DecidableEq L] (a : ℝ) {F : (L → ℝ) → ℝ}
    (hf : MA F) : MA (fun p => a * F p) := by
  intro p i
  dsimp only
  rw [hf p i]
  ring

private theorem ma_sum {L A : Type} [DecidableEq L] (S : Finset A)
    (F : A → (L → ℝ) → ℝ) (hf : ∀ a, MA (F a)) :
    MA (fun p => ∑ a ∈ S, F a p) := by
  intro p i
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => hf a p i

private theorem ma_missing {L : Type} [DecidableEq L] (j : L) :
    MA (fun p => 1-p j) := by
  intro p i
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h] <;> ring

private theorem ma_prod {L : Type} [DecidableEq L] (S : Finset L) :
    MA (fun p => ∏ j ∈ S, p j) := by
  intro p i
  dsimp only
  have same (a : ℝ) (U : Finset L) (hu : i ∉ U) :
      (∏ j ∈ U, Function.update p i a j) = ∏ j ∈ U, p j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hn : j ≠ i := by rintro rfl; exact hu hj
    simp [Function.update_of_ne hn]
  by_cases hi : i ∈ S
  · have peel (f : L → ℝ) :
        (∏ j ∈ S, f j) = f i * ∏ j ∈ S.erase i, f j := calc
      _ = ∏ j ∈ insert i (S.erase i), f j := by rw [Finset.insert_erase hi]
      _ = _ := by rw [Finset.prod_insert (by simp)]
    rw [peel p, peel (Function.update p i 1), peel (Function.update p i 0),
      same 1 _ (by simp), same 0 _ (by simp)]
    simp
  · rw [same 1 S hi, same 0 S hi]
    ring

private theorem ma_round {L : Type} [Fintype L] [DecidableEq L]
    {F : (L → ℝ) → ℝ} (hF : MA F) (q : L → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    ∃ T : Finset L, F q ≤ F (fun i => if i ∈ T then 1 else 0) := by
  classical
  have aux (S : Finset L) : ∀ (p : L → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
      (∀ i ∉ S, p i = 0 ∨ p i = 1) →
      ∃ T : Finset L, F p ≤ F (fun i => if i ∈ T then 1 else 0) := by
    induction S using Finset.induction_on with
    | empty =>
      intro p _ fixed
      let T := Finset.univ.filter (fun i => p i = 1)
      refine ⟨T, le_of_eq (congrArg F ?_)⟩
      funext i
      rcases fixed i (by simp) with hi | hi <;> simp [T, hi]
    | @insert i S hi ih =>
      intro p hp fixed
      have step (a : ℝ) (ha : a = 0 ∨ a = 1) (hh : F p ≤ F (Function.update p i a)) :
          ∃ T : Finset L, F p ≤ F (fun j => if j ∈ T then 1 else 0) := by
        have ha' : 0 ≤ a ∧ a ≤ 1 := by rcases ha with rfl | rfl <;> norm_num
        have hb (j : L) : 0 ≤ Function.update p i a j ∧ Function.update p i a j ≤ 1 := by
          by_cases h : j = i
          · simpa [h] using ha'
          · simpa [Function.update_of_ne h] using hp j
        have hf (j : L) (hj : j ∉ S) :
            Function.update p i a j = 0 ∨ Function.update p i a j = 1 := by
          by_cases h : j = i
          · simpa [h] using ha
          · simpa [Function.update_of_ne h] using fixed j (by simp [h,hj])
        obtain ⟨T,hT⟩ := ih (Function.update p i a) hb hf
        exact ⟨T,hh.trans hT⟩
      rcases le_total (F (Function.update p i 0)) (F (Function.update p i 1)) with h | h
      · apply step 1 (Or.inr rfl)
        nlinarith only [hF p i, mul_nonneg (sub_nonneg.mpr (hp i).2) (sub_nonneg.mpr h)]
      · apply step 0 (Or.inl rfl)
        nlinarith only [hF p i, mul_nonneg (hp i).1 (sub_nonneg.mpr h)]
  exact aux Finset.univ q hq (by simp)

private theorem bit_prod {L : Type} [DecidableEq L] (T S : Finset L) :
    (∏ i ∈ S, if i ∈ T then (1 : ℝ) else 0) = if S ⊆ T then 1 else 0 := by
  by_cases h : S ⊆ T
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun i hi => if_pos (h hi))
  · rw [if_neg h]
    obtain ⟨i,hi,ht⟩ : ∃ i ∈ S, i ∉ T := by
      by_contra! hh
      exact h (fun i hi => hh i hi)
    exact Finset.prod_eq_zero hi (if_neg ht)

/-- Take the labels to be independent centers, `C v` the labels whose selection
deletes `v`, and `w = 1`. Labels outside `T` are selected. Extra zero-weight
labels allow additional thinning. With `s = B/A` and `A > 0`, the certified
residual contribution simplifies to `k * A * potential (B/A)`. -/
theorem blocker_residual_certificate {V L : Type} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : V → Finset L) (q w : L → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (k s : ℝ) (hk : 0 ≤ k) (hs : 0 ≤ s) :
    let A := ∑ v : V, ∏ i ∈ C v, q i
    let B := ∑ v : V, ∑ u ∈ G.neighborFinset v, ∏ i ∈ C v ∪ C u, q i
    ∃ T : Finset L,
      let U := Finset.univ.filter (fun v => C v ⊆ T)
      (∑ i : L, w i * (1-q i)) +
        k * ((potential s + price s*s)*A - price s*B) ≤
        (∑ i ∈ Finset.univ \ T, w i) +
          k * ∑ v ∈ U, potential ((G.neighborFinset v ∩ U).card : ℝ) := by
  classical
  let mass := fun p : L → ℝ => ∑ v : V, ∏ i ∈ C v, p i
  let edges := fun p : L → ℝ => ∑ v : V, ∑ u ∈ G.neighborFinset v, ∏ i ∈ C v ∪ C u, p i
  let earn := fun p : L → ℝ => ∑ i : L, w i * (1-p i)
  let a := potential s + price s*s
  let F := fun p : L → ℝ => earn p + k*(a*mass p + (-price s)*edges p)
  have hm : MA mass := ma_sum _ _ (fun v => ma_prod (C v))
  have he : MA edges := ma_sum _ _ (fun v =>
    ma_sum (G.neighborFinset v) _ (fun u => ma_prod (C v ∪ C u)))
  have hw : MA earn := ma_sum _ _ (fun i => ma_scale (w i) (ma_missing i))
  have hF : MA F := ma_add hw (ma_scale k (ma_add (ma_scale a hm) (ma_scale (-price s) he)))
  obtain ⟨T,hT⟩ := ma_round hF q hq
  let bit := fun i : L => if i ∈ T then (1 : ℝ) else 0
  let U := Finset.univ.filter (fun v => C v ⊆ T)
  let d := fun v : V => ((G.neighborFinset v ∩ U).card : ℝ)
  have mT : mass bit = (U.card : ℝ) := calc
    _ = ∑ v : V, if C v ⊆ T then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl (fun v _ => bit_prod T (C v))
    _ = _ := by rw [← Finset.sum_filter]; simp [U]
  have hu (v u : V) : C v ∪ C u ⊆ T ↔ C v ⊆ T ∧ C u ⊆ T := by
    constructor
    · intro h
      exact ⟨fun _ hi => h (Finset.mem_union.mpr (Or.inl hi)),
        fun _ hi => h (Finset.mem_union.mpr (Or.inr hi))⟩
    · rintro ⟨hv,hw'⟩ i hi
      exact (Finset.mem_union.mp hi).elim (fun h => hv h) (fun h => hw' h)
  have row (v : V) :
      (∑ u ∈ G.neighborFinset v, ∏ i ∈ C v ∪ C u, bit i) =
        if C v ⊆ T then d v else 0 := by
    dsimp only [bit]
    simp_rw [bit_prod, hu]
    by_cases h : C v ⊆ T
    · simp only [h, true_and, if_true]
      have hset : (G.neighborFinset v).filter (fun u => C u ⊆ T) =
          G.neighborFinset v ∩ U := by ext u; simp [U]
      rw [← Finset.sum_filter, hset]
      simp [d]
    · simp [h]
  have eT : edges bit = ∑ v ∈ U, d v := calc
    _ = ∑ v : V, if C v ⊆ T then d v else 0 := Finset.sum_congr rfl (fun v _ => row v)
    _ = _ := by rw [← Finset.sum_filter]
  have wT : earn bit = ∑ i ∈ Finset.univ \ T, w i := by
    have ht : Finset.univ \ T = Finset.univ.filter (fun i => i ∉ T) := by ext i; simp
    rw [ht, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ T <;> simp [bit,hi]
  have point (v : V) : a + (-price s)*d v ≤ potential (d v) := by
    have hd : 0 ≤ d v := by dsimp [d]; positivity
    dsimp only [a]
    nlinarith only [supporting_line hs hd]
  have total : a*(U.card : ℝ) + (-price s)*(∑ v ∈ U, d v) ≤ ∑ v ∈ U, potential (d v) := by
    have ht := Finset.sum_le_sum (s := U) (fun v _ => point v)
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      mul_comm (U.card : ℝ) a] using ht
  refine ⟨T, ?_⟩
  change earn q + k*(a*mass q - price s*edges q) ≤
    (∑ i ∈ Finset.univ \ T, w i) + k*∑ v ∈ U, potential (d v)
  change earn q + k*(a*mass q + (-price s)*edges q) ≤
    earn bit + k*(a*mass bit + (-price s)*edges bit) at hT
  rw [mT,eT,wT] at hT
  linarith only [hT, mul_le_mul_of_nonneg_left total hk]

end BlockerResidual
```
