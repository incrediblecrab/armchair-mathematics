```lean
open Polynomial
open scoped BigOperators

private theorem hp_prod_bound (z : ℂ) (hz : 0 ≤ z.im) (s : Multiset ℂ)
    (hs : ∀ a ∈ s, a.im ≤ 0) :
    z.im ^ s.card ≤ ‖(s.map (fun a => z - a)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have ht := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
    have hza : z.im ≤ ‖z - a‖ := calc
      z.im ≤ (z - a).im := by simp only [Complex.sub_im]; linarith
      _ ≤ |(z - a).im| := le_abs_self _
      _ ≤ _ := Complex.abs_im_le_norm _
    simpa [pow_succ, mul_comm] using mul_le_mul hza ht (pow_nonneg hz _) (norm_nonneg _)

private theorem hp_monic_eval_bound (q : Polynomial ℂ) (hm : q.Monic)
    (h : ∀ w : ℂ, q.eval w = 0 → w.im ≤ 0) (z : ℂ) (hz : 0 ≤ z.im) :
    z.im ^ q.natDegree ≤ ‖q.eval z‖ := by
  have hr := hp_prod_bound z hz q.roots
    (fun a ha => h a ((Polynomial.mem_roots hm.ne_zero).mp ha))
  rwa [(IsAlgClosed.splits q).natDegree_eq_card_roots,
    (IsAlgClosed.splits q).eval_eq_prod_roots, hm.leadingCoeff, one_mul]

theorem lowerHalfPlane_invariant {U : Type} [TopologicalSpace U] [PreconnectedSpace U]
    (q : U → Polynomial ℂ) (d : ℕ) (R : ℝ)
    (hm : ∀ u, (q u).Monic) (hd : ∀ u, (q u).natDegree = d)
    (hc : Continuous (fun t : U × ℂ => (q t.1).eval t.2))
    (hR : ∀ u z, (q u).eval z = 0 → ‖z‖ ≤ R)
    (hn : ∀ u z, (q u).eval z = 0 → z.im ≠ 0)
    (u₀ : U) (h₀ : ∀ z, (q u₀).eval z = 0 → z.im < 0) :
    ∀ u z, (q u).eval z = 0 → z.im < 0 := by
  let G : Set U := {u | ∀ z : ℂ, 0 < z.im → z.im ^ d ≤ ‖(q u).eval z‖}
  have hg (u : U) : u ∈ G ↔ ∀ z, (q u).eval z = 0 → z.im < 0 := by
    constructor
    · intro h z hz
      apply lt_of_le_of_ne _ (hn u z hz)
      by_contra! hpos
      have hh := h z hpos
      rw [hz, norm_zero] at hh
      exact (not_lt_of_ge hh) (pow_pos hpos _)
    · intro h z hz
      simpa only [hd u] using hp_monic_eval_bound _ (hm u)
        (fun w hw => (h w hw).le) z hz.le
  have hgC : IsClosed G := by
    change IsClosed {u : U | ∀ z : ℂ, ∀ _ : 0 < z.im, z.im ^ d ≤ ‖(q u).eval z‖}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((hc.comp (continuous_id.prodMk continuous_const)).norm)
  let B := Metric.closedBall (0 : ℂ) R
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) R)
  let S : Set (U × B) := {t | (q t.1).eval (t.2 : ℂ) = 0 ∧ 0 ≤ (t.2 : ℂ).im}
  have hs : IsClosed S := by
    exact (isClosed_eq (hc.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))) continuous_const).inter
      (isClosed_le continuous_const
        (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)))
  have heq : Prod.fst '' S = Gᶜ := by
    ext u
    constructor
    · rintro ⟨⟨v,z⟩, ⟨hz, hi⟩, rfl⟩ hu
      exact (not_lt_of_ge hi) ((hg v).mp hu _ hz)
    · intro hu
      change ¬ u ∈ G at hu
      rw [hg] at hu
      push Not at hu
      obtain ⟨z, hz, hi⟩ := hu
      have hb : z ∈ B := by simpa [B, Metric.mem_closedBall] using hR u z hz
      exact ⟨(u, ⟨z,hb⟩), ⟨hz,hi⟩, rfl⟩
  have hgO : IsOpen G := isClosed_compl_iff.mp
    (heq ▸ isClosedMap_fst_of_compactSpace S hs)
  have hall := (show IsClopen G from ⟨hgC, hgO⟩).eq_univ ⟨u₀, (hg u₀).mpr h₀⟩
  intro u
  exact (hg u).mp (hall ▸ Set.mem_univ _)

theorem hp_root_bound (q : Polynomial ℂ) (hm : q.Monic) (z : ℂ) (hz : q.eval z = 0) :
    ‖z‖ ≤ 1 + ∑ i ∈ Finset.range q.natDegree, ‖q.coeff i‖ := by
  classical
  have hs : 0 ≤ ∑ i ∈ Finset.range q.natDegree, ‖q.coeff i‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases h : ‖z‖ ≤ 1
  · linarith
  have h1 : 1 ≤ ‖z‖ := le_of_lt (lt_of_not_ge h)
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ,
    show q.coeff q.natDegree = 1 from hm.leadingCoeff, one_mul] at hz
  cases hd : q.natDegree with
  | zero => simp [hd] at hz
  | succ k =>
    rw [hd] at hz hs
    have he : z ^ (k+1) = -(∑ i ∈ Finset.range (k+1), q.coeff i * z ^ i) := by
      linear_combination hz
    have hb : ‖z‖ ^ (k+1) ≤ (∑ i ∈ Finset.range (k+1), ‖q.coeff i‖) * ‖z‖ ^ k := calc
      ‖z‖ ^ (k+1) = ‖∑ i ∈ Finset.range (k+1), q.coeff i * z ^ i‖ := by
        rw [← norm_pow, he, norm_neg]
      _ ≤ ∑ i ∈ Finset.range (k+1), ‖q.coeff i * z ^ i‖ := norm_sum_le _ _
      _ ≤ _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1
          (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (norm_nonneg _)
    rw [pow_succ, mul_comm (‖z‖ ^ k)] at hb
    have hp : 0 < ‖z‖ ^ k := pow_pos (by linarith) _
    have := le_of_mul_le_mul_right hb hp
    linarith

theorem lowerHalfPlane_of_compact_family {U : Type} [TopologicalSpace U]
    [CompactSpace U] [PreconnectedSpace U] (q : U → Polynomial ℂ) (d : ℕ)
    (hd : ∀ u, (q u).natDegree ≤ d) (hne : ∀ u, (q u).coeff d ≠ 0)
    (hc : ∀ i, Continuous fun u => (q u).coeff i)
    (hn : ∀ u z, (q u).eval z = 0 → z.im ≠ 0)
    (u₀ : U) (h₀ : ∀ z, (q u₀).eval z = 0 → z.im < 0) :
    ∀ u z, (q u).eval z = 0 → z.im < 0 := by
  classical
  let Q (u : U) := C ((q u).coeff d)⁻¹ * q u
  have hdeg (u : U) : (Q u).natDegree = d := by
    dsimp only [Q]
    rw [Polynomial.natDegree_C_mul (inv_ne_zero (hne u))]
    exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (hd u) (hne u)
  have hmon (u : U) : (Q u).Monic := by
    change (Q u).coeff (Q u).natDegree = 1
    rw [hdeg, Q, Polynomial.coeff_C_mul, inv_mul_cancel₀ (hne u)]
  have hzero (u : U) (z : ℂ) : (Q u).eval z = 0 ↔ (q u).eval z = 0 := by
    simp [Q, hne u]
  have hcoeff (i : ℕ) : Continuous fun u => (Q u).coeff i := by
    simp only [Q, Polynomial.coeff_C_mul]
    exact ((hc d).inv₀ hne).mul (hc i)
  have hev : Continuous fun t : U × ℂ => (Q t.1).eval t.2 := by
    simp only [Polynomial.eval_eq_sum_range, hdeg]
    apply continuous_finsetSum
    intro i _
    exact ((hcoeff i).comp continuous_fst).mul (continuous_snd.pow i)
  let r (u : U) : ℝ := 1 + ∑ i ∈ Finset.range d, ‖(Q u).coeff i‖
  have hr : Continuous r := by
    dsimp only [r]
    apply Continuous.add continuous_const
    apply continuous_finsetSum
    intro i _
    exact (hcoeff i).norm
  obtain ⟨um, _, hum⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set U).Nonempty from ⟨u₀, Set.mem_univ _⟩) hr.continuousOn
  have hbound (u : U) (z : ℂ) (hz : (Q u).eval z = 0) : ‖z‖ ≤ r um := calc
    ‖z‖ ≤ r u := by simpa only [r, hdeg] using hp_root_bound _ (hmon u) z hz
    _ ≤ r um := hum (Set.mem_univ u)
  have hall := lowerHalfPlane_invariant Q d (r um) hmon hdeg hev hbound
    (fun u z hz => hn u z ((hzero u z).mp hz)) u₀
    (fun z hz => h₀ z ((hzero u₀ z).mp hz))
  intro u z hz
  exact hall u z ((hzero u z).mpr hz)
```
