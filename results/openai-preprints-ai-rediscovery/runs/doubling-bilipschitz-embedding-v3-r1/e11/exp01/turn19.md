```lean
namespace DemandCuts

private def RamseyLevel (T : Type*) (r : ℕ) : Prop :=
  ∀ m : ℕ, ∃ L : ℕ, ∀ A : Finset ℕ, L ≤ A.card → ∀ f : Finset ℕ → T,
    ∃ B : Finset ℕ, B ⊆ A ∧ m ≤ B.card ∧
      ∃ c : T, ∀ s ⊆ B, s.card = r → f s = c

private theorem ramsey_level (T : Type*) [Fintype T] [Nonempty T] (r : ℕ) :
    RamseyLevel T r := by
  classical
  induction r with
  | zero =>
    intro m
    refine ⟨m, ?_⟩
    intro A hA f
    refine ⟨A, fun _ hz => hz, hA, f ∅, ?_⟩
    intro s _ hs
    rw [Finset.card_eq_zero.mp hs]
  | succ r ih =>
    have anchors (k : ℕ) : ∃ L : ℕ, ∀ A : Finset ℕ, L ≤ A.card →
        ∀ f : Finset ℕ → T, ∃ B : Finset ℕ, B ⊆ A ∧ k ≤ B.card ∧
          ∃ g : ℕ → T, ∀ s ⊆ B, s.card = r+1 → ∃ z ∈ s, f s = g z := by
      induction k with
      | zero =>
        refine ⟨0, ?_⟩
        intro A _ f
        refine ⟨∅, Finset.empty_subset A, by simp,
          fun _ => Classical.choice (inferInstance : Nonempty T), ?_⟩
        intro s hs he
        have H := Finset.card_le_card hs
        simp only [Finset.card_empty] at H
        omega
      | succ k ik =>
        obtain ⟨N, hN⟩ := ik
        obtain ⟨M, hM⟩ := ih N
        refine ⟨M+1, ?_⟩
        intro A hA f
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
        obtain ⟨B, hB, hBN, c, hc⟩ := hM (A.erase x)
          (by rw [Finset.card_erase_of_mem hx]; omega) (fun s => f (insert x s))
        obtain ⟨C, hC, hCk, g, hg⟩ := hN B hBN f
        have hCA : C ⊆ A.erase x := fun _ hz => hB (hC hz)
        have hxC : x ∉ C := fun hz => (Finset.mem_erase.mp (hCA hz)).1 rfl
        refine ⟨insert x C, ?_, ?_, fun z => if z = x then c else g z, ?_⟩
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hx
          · exact Finset.mem_of_mem_erase (hCA hz)
        · simpa [hxC] using Nat.succ_le_succ hCk
        · intro s hs he
          by_cases hxs : x ∈ s
          · have hsB : s.erase x ⊆ B := by
              intro z hz
              obtain ⟨hzx, hzs⟩ := Finset.mem_erase.mp hz
              exact hC ((Finset.mem_insert.mp (hs hzs)).resolve_left hzx)
            have her : (s.erase x).card = r := by
              rw [Finset.card_erase_of_mem hxs, he]
              omega
            refine ⟨x, hxs, ?_⟩
            simpa [Finset.insert_erase hxs] using hc (s.erase x) hsB her
          · have hsC : s ⊆ C := by
              intro z hz
              rcases Finset.mem_insert.mp (hs hz) with rfl | hzC
              · exact (hxs hz).elim
              · exact hzC
            obtain ⟨z, hzs, hcol⟩ := hg s hsC he
            have hz : z ≠ x := fun heq => hxs (heq ▸ hzs)
            exact ⟨z, hzs, by simpa [hz] using hcol⟩
    intro m
    obtain ⟨L, hL⟩ := anchors (Fintype.card T * m + 1)
    refine ⟨L, ?_⟩
    intro A hA f
    obtain ⟨B, hB, hcard, g, hg⟩ := hL A hA f
    let Q (c : T) := B.filter (fun z => g z = c)
    have big : ∃ c, m ≤ (Q c).card := by
      by_contra! hn
      have hsub : B ⊆ Finset.univ.biUnion Q := by
        intro z hz
        exact Finset.mem_biUnion.mpr ⟨g z, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩
      have H : B.card ≤ Fintype.card T * m := calc
        B.card ≤ (Finset.univ.biUnion Q).card := Finset.card_le_card hsub
        _ ≤ ∑ c : T, (Q c).card := Finset.card_biUnion_le
        _ ≤ ∑ _c : T, m := Finset.sum_le_sum fun c _ => (hn c).le
        _ = _ := by simp [nsmul_eq_mul]
      omega
    obtain ⟨c, hc⟩ := big
    refine ⟨Q c, fun _ hz => hB (Finset.mem_filter.mp hz).1, hc, c, ?_⟩
    intro s hs he
    obtain ⟨z, hz, hcol⟩ := hg s (fun _ hz => (Finset.mem_filter.mp (hs hz)).1) he
    exact hcol.trans (Finset.mem_filter.mp (hs hz)).2

private theorem ramsey_sizes (T : Type*) [Fintype T] [Nonempty T] (r : ℕ) :
    ∀ m : ℕ, ∃ L : ℕ, ∀ A : Finset ℕ, L ≤ A.card → ∀ f : Finset ℕ → T,
      ∃ B : Finset ℕ, B ⊆ A ∧ m ≤ B.card ∧
        ∀ s ⊆ B, ∀ t ⊆ B, s.card = t.card → s.card ≤ r → f s = f t := by
  induction r with
  | zero =>
    intro m
    refine ⟨m, ?_⟩
    intro A hA f
    refine ⟨A, fun _ hz => hz, hA, ?_⟩
    intro s _ t _ he h
    rw [Finset.card_eq_zero.mp (show s.card = 0 by omega),
      Finset.card_eq_zero.mp (show t.card = 0 by omega)]
  | succ r ih =>
    intro m
    obtain ⟨N, hN⟩ := ih m
    obtain ⟨L, hL⟩ := ramsey_level T (r+1) N
    refine ⟨L, ?_⟩
    intro A hA f
    obtain ⟨C, hCA, hCN, c, hc⟩ := hL A hA f
    obtain ⟨B, hBC, hBm, hB⟩ := hN C hCN f
    refine ⟨B, fun _ hz => hCA (hBC hz), hBm, ?_⟩
    intro s hs t ht he hle
    by_cases h : s.card ≤ r
    · exact hB s hs t ht he h
    · have hsr : s.card = r+1 := by omega
      exact (hc s (fun _ hz => hBC (hs hz)) hsr).trans
        (hc t (fun _ hz => hBC (ht hz)) (he.symm.trans hsr)).symm

abbrev MarkPattern := (Fin 4 → Bool) × (Fin 4 → Bool → Fin 8)

def markTest {X : Type*} [PseudoMetricSpace X] (F : Bool → ℕ → ℕ → X)
    (s : Finset ℕ) (pat : MarkPattern) : Prop :=
  let read (j : Fin 8) := (s.sort (· ≤ ·)).getD j.val 0
  let p (k : Fin 4) := F (pat.1 k) (read (pat.2 k false)) (read (pat.2 k true))
  dist (p 2) (p 3) < dist (p 0) (p 1) / 162

theorem finite_mark_extraction (m : ℕ) :
    ∃ L : ℕ, ∀ {X : Type} [PseudoMetricSpace X] (F : Bool → ℕ → ℕ → X),
      ∃ B : Finset ℕ, B ⊆ Finset.range L ∧ m ≤ B.card ∧
        ∀ s ⊆ B, ∀ t ⊆ B, s.card = t.card → s.card ≤ 8 →
          ∀ pat, markTest F s pat ↔ markTest F t pat := by
  classical
  obtain ⟨L, hL⟩ := ramsey_sizes (MarkPattern → Bool) 8 m
  refine ⟨L, ?_⟩
  intro X _ F
  let color (s : Finset ℕ) (pat : MarkPattern) := decide (markTest F s pat)
  obtain ⟨B, hB, hm, hom⟩ := hL (Finset.range L) (by simp) color
  refine ⟨B, hB, hm, ?_⟩
  intro s hs t ht he hle pat
  have H := congrFun (hom s hs t ht he hle) pat
  by_cases h₁ : markTest F s pat <;> by_cases h₂ : markTest F t pat <;>
    simp [color, h₁, h₂] at H ⊢

end DemandCuts
```
