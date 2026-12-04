```lean
namespace SpineGlue

-- Use a mesh proportional to each site's own height. Only sites of
-- comparable heights need different colors, even across scale boundaries.
def siteConflict {X : Type*} [PseudoMetricSpace X] (h : X → ℝ) (p q : X) : Prop :=
  h p ≤ 8*h q ∧ h q ≤ 8*h p ∧ dist p q < 20*h p ∧ dist p q < 20*h q

theorem adaptive_net {X : Type*} [PseudoMetricSpace X] (h : X → ℝ)
    (hh : ∀ x, 0 ≤ h x) (w : ℝ) (hw : 0 ≤ w) (A : Finset X) :
    ∃ N : Finset X, N ⊆ A ∧
      (∀ x ∈ A, ∃ p ∈ N, dist x p ≤ w*h x) ∧
      (∀ p ∈ N, ∀ q ∈ N, p ≠ q → w * min (h p) (h q) ≤ dist p q) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert x A hx ih =>
    obtain ⟨N, hNA, hcov, hsep⟩ := ih
    by_cases H : ∃ p ∈ N, dist x p < w * min (h x) (h p)
    · refine ⟨N, fun p hp => Finset.mem_insert_of_mem (hNA hp), ?_, hsep⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with he | hy'
      · subst y
        obtain ⟨p, hp, hd⟩ := H
        exact ⟨p, hp, hd.le.trans (mul_le_mul_of_nonneg_left (min_le_left ..) hw)⟩
      · exact hcov y hy'
    · have hfar (q : X) (hq : q ∈ N) : w * min (h x) (h q) ≤ dist x q :=
        le_of_not_gt (fun hd => H ⟨q, hq, hd⟩)
      refine ⟨insert x N, ?_, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with he | hy'
        · simp [he]
        · exact Finset.mem_insert_of_mem (hNA hy')
      · intro y hy
        rcases Finset.mem_insert.mp hy with he | hy'
        · subst y
          exact ⟨x, by simp, by simpa using mul_nonneg hw (hh x)⟩
        · obtain ⟨p, hp, hd⟩ := hcov y hy'
          exact ⟨p, Finset.mem_insert_of_mem hp, hd⟩
      · intro p hp q hq hpq
        rcases Finset.mem_insert.mp hp with he | hp'
        · subst p
          exact hfar q ((Finset.mem_insert.mp hq).resolve_left hpq.symm)
        · rcases Finset.mem_insert.mp hq with he | hq'
          · subst q
            rw [min_comm, dist_comm]
            exact hfar p hp'
          · exact hsep p hp' q hq' hpq

private theorem color_relation {X : Type*} (R : X → X → Prop)
    (hsym : ∀ x y, R x y → R y x) (B : ℕ) (N : Finset X)
    (cap : ∀ x ∈ N, ∀ T : Finset X, T ⊆ N → (∀ y ∈ T, R y x) → T.card ≤ B) :
    ∃ col : X → ℕ, (∀ p ∈ N, col p < B+1) ∧
      ∀ p ∈ N, ∀ q ∈ N, p ≠ q → R p q → col p ≠ col q := by
  classical
  induction N using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | insert x N hx ih =>
    obtain ⟨f, hf, hdiff⟩ := ih (fun y hy T hT hd =>
      cap y (Finset.mem_insert_of_mem hy) T (fun z hz => Finset.mem_insert_of_mem (hT hz)) hd)
    let T := N.filter (fun y => R y x)
    have hc : T.card ≤ B := cap x (by simp) T
      (fun z hz => Finset.mem_insert_of_mem (Finset.mem_filter.mp hz).1)
      (fun z hz => (Finset.mem_filter.mp hz).2)
    have hci : (T.image f).card ≤ T.card := Finset.card_image_le
    have hex : ∃ t ∈ Finset.range (B+1), t ∉ T.image f := by
      by_contra hno
      have hsub : Finset.range (B+1) ⊆ T.image f := by
        intro t ht
        by_contra hnot
        exact hno ⟨t, ht, hnot⟩
      have hc' := Finset.card_le_card hsub
      rw [Finset.card_range] at hc'
      omega
    obtain ⟨t, ht, hnot⟩ := hex
    have fresh (y : X) (hy : y ∈ N) (hd : R y x) : t ≠ f y := by
      intro he
      exact hnot (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hd⟩, he.symm⟩)
    refine ⟨fun y => if y = x then t else f y, ?_, ?_⟩
    · intro y hy
      by_cases he : y = x
      · simpa [he] using Finset.mem_range.mp ht
      · simpa [he] using hf y ((Finset.mem_insert.mp hy).resolve_left he)
    · intro p hp q hq hpq hd
      by_cases hpx : p = x
      · subst p
        have hqx : q ≠ x := hpq.symm
        have hq' := (Finset.mem_insert.mp hq).resolve_left hqx
        simpa [hqx] using fresh q hq' (hsym _ _ hd)
      · have hp' := (Finset.mem_insert.mp hp).resolve_left hpx
        by_cases hqx : q = x
        · subst q
          simpa [hpx] using (fresh p hp' hd).symm
        · have hq' := (Finset.mem_insert.mp hq).resolve_left hqx
          simpa [hpx, hqx] using hdiff p hp' q hq' hpq hd

theorem adaptive_colored_sites {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    (h : S → ℝ) (hh : ∀ x, 0 ≤ h x) (A : Finset S) (hA : ∀ x ∈ A, 0 < h x)
    (w : ℝ) (hw : 0 < w) (n : ℕ) (hn : 320 ≤ (2 : ℝ)^n * w) :
    ∃ (N : Finset S) (col : S → ℕ), N ⊆ A ∧
      (∀ x ∈ A, ∃ p ∈ N, dist x p ≤ w*h x) ∧
      (∀ p ∈ N, col p < b^n+1) ∧
      ∀ p ∈ N, ∀ q ∈ N, col p = col q → siteConflict h p q → p = q := by
  obtain ⟨N, hNA, hcov, hsep⟩ := adaptive_net h hh w hw.le A
  have cap (x : S) (hx : x ∈ N) (T : Finset S) (hT : T ⊆ N)
      (hd : ∀ y ∈ T, siteConflict h y x) : T.card ≤ b^n := by
    have hpos := hA x (hNA hx)
    apply prism_pack_labels hb (fun z : S => z) (w*h x/16) (by positivity) n x T
    · intro p hp
      exact (hd p hp).2.2.2.trans_le (by
        linarith only [mul_le_mul_of_nonneg_right hn hpos.le])
    · intro p hp q hq hpq
      have lo : h x / 8 ≤ min (h p) (h q) :=
        le_min (by linarith only [(hd p hp).2.1]) (by linarith only [(hd q hq).2.1])
      have J := mul_le_mul_of_nonneg_left lo hw.le
      change 2*(w*h x/16) ≤ dist p q
      linarith only [J, hsep p (hT hp) q (hT hq) hpq]
  have symm (p q : S) (H : siteConflict h p q) : siteConflict h q p := by
    obtain ⟨a, b', c, d⟩ := H
    exact ⟨b', a, by rwa [dist_comm], by rwa [dist_comm]⟩
  obtain ⟨col, hc, hdiff⟩ := color_relation (siteConflict h) symm (b^n) N cap
  refine ⟨N, col, hNA, hcov, hc, ?_⟩
  intro p hp q hq he H
  by_contra hpq
  exact hdiff p hp q hq hpq H he

end SpineGlue
```
