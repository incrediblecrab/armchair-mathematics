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
    apply isClosed_setOf_forall
    intro z
    apply isClosed_setOf_forall
    intro _
    exact isClosed_le continuous_const ((hc.comp (continuous_id.prodMk continuous_const)).norm)
  let B := Metric.closedBall (0 : ℂ) R
  letI : CompactSpace B := (isCompact_closedBall (0 : ℂ) R).compactSpace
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
      push_neg at hu
      obtain ⟨z, hz, hi⟩ := hu
      have hb : z ∈ B := by simpa [B, Metric.mem_closedBall] using hR u z hz
      exact ⟨(u, ⟨z,hb⟩), ⟨hz,hi⟩, rfl⟩
  have hgO : IsOpen G := isClosed_compl_iff.mp
    (heq ▸ isClosedMap_fst_of_compactSpace S hs)
  have hall := (show IsClopen G from ⟨hgC, hgO⟩).eq_univ ⟨u₀, (hg u₀).mpr h₀⟩
  intro u
  exact (hg u).mp (hall ▸ Set.mem_univ _)

example (q : Polynomial ℂ) (z : ℂ) (hz : q.IsRoot z) (hq : q ≠ 0) :
    ‖z‖₊ ≤ q.cauchyBound := by exact?
```

