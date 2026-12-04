```lean
set_option maxHeartbeats 2000000 in
/-- On a face with accepting base and accepting single additions, the
minimal rejecting pairs determine the entire face unless there is a
four-coordinate return. It suffices to check returns on three-edge stars:
their center belongs to every rejecting pair on the four coordinates. -/
theorem forbidden_pairs_star_test {I : Type} [Fintype I] [DecidableEq I]
    (g : Finset I → Bool)
    (budget : ∀ X : Finset I,
      2 * ((Finset.univ \ X).filter (fun k => g (insert k X) ≠ g X)).card +
      3 * (X.filter (fun k => g (X.erase k) ≠ g X)).card ≤
        (if g X then 9 else 6))
    (A T : Finset I) (hAT : Disjoint A T) (E : Finset (Finset I))
    (pairs : ∀ B ∈ E, B.card = 2)
    (small : ∀ S ⊆ T, S.card ≤ 2 →
      (g (A ∪ S) = false ↔ ∃ B ∈ E, B ⊆ S))
    (stars : ∀ S ⊆ T, S.card = 4 →
      3 ≤ (E.filter fun B => B ⊆ S).card →
      (∃ c ∈ S, ∀ B ∈ E, B ⊆ S → c ∈ B) → g (A ∪ S) = false) :
    ∀ S ⊆ T, g (A ∪ S) = false ↔ ∃ B ∈ E, B ⊆ S := by
  classical
  let up (Y : Finset I) := (Finset.univ \ Y).filter (fun k => g (insert k Y) ≠ g Y)
  let down (Y : Finset I) := Y.filter (fun k => g (Y.erase k) ≠ g Y)
  have cap (Y : Finset I) :
      2 * (up Y).card + 3 * (down Y).card ≤ (if g Y then 9 else 6) := budget Y
  have trim (R : Finset I) (hR : R ⊆ T) (k : I) (hk : k ∈ R) :
      (A ∪ R).erase k = A ∪ R.erase k := by
    have hn : k ∉ A := fun ha => Finset.disjoint_left.mp hAT ha (hR hk)
    ext z
    simp only [Finset.mem_union, Finset.mem_erase]
    grind
  have keep {B R : Finset I} {k : I} (h : B ⊆ R) (hn : k ∉ B) :
      B ⊆ R.erase k := by
    intro z hz
    refine Finset.mem_erase.mpr ⟨?_, h hz⟩
    rintro rfl
    exact hn hz
  have outside {R B : Finset I} (h : ¬ R ⊆ B) : ∃ k ∈ R, k ∉ B := by
    by_contra he
    apply h
    intro k hk
    by_contra hn
    exact he ⟨k, hk, hn⟩
  suffices H : ∀ m : ℕ, ∀ S ⊆ T, S.card = m →
      (g (A ∪ S) = false ↔ ∃ B ∈ E, B ⊆ S) from fun S hS => H _ S hS rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hS hm
    by_cases tiny : S.card ≤ 2
    · exact small S hS tiny
    have recurs (R : Finset I) (hR : R ⊆ S) (hlt : R.card < S.card) :
        g (A ∪ R) = false ↔ ∃ B ∈ E, B ⊆ R :=
      ih R.card (by omega) R (hR.trans hS) rfl
    have shorter (k : I) (hk : k ∈ S) : (S.erase k).card < S.card := by
      rw [Finset.card_erase_of_mem hk]
      omega
    constructor
    · intro hz
      by_contra hn
      have sub : S ⊆ down (A ∪ S) := by
        intro k hk
        have hd := Finset.erase_subset k S
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_right A hk, ?_⟩
        rw [trim S hS k hk, hz]
        intro he
        obtain ⟨B, hB, hBR⟩ := (recurs _ hd (shorter k hk)).mp he
        exact hn ⟨B, hB, hBR.trans hd⟩
      have hc := Finset.card_le_card sub
      have hb := cap (A ∪ S)
      simp only [hz, Bool.false_eq_true, ite_false] at hb
      omega
    · rintro ⟨B, hB, hBS⟩
      cases he : g (A ∪ S) with
      | false => rfl
      | true =>
        exfalso
        have hb := cap (A ∪ S)
        simp only [he, ite_true] at hb
        have sensitive (k : I) (hk : k ∈ S) (D : Finset I) (hD : D ∈ E)
            (hDS : D ⊆ S) (hn : k ∉ D) : k ∈ down (A ∪ S) := by
          have hz := (recurs _ (Finset.erase_subset k S) (shorter k hk)).mpr
            ⟨D, hD, keep hDS hn⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_right A hk,
            by rw [trim S hS k hk, hz, he]; decide⟩
        -- A predecessor with exactly one forbidden pair cannot return:
        -- deleting either member accepts, exhausting its rejecting budget.
        have unique_impossible (k : I) (hk : k ∈ S) (hkeep : B ⊆ S.erase k)
            (uniq : ∀ D ∈ E, D ⊆ S.erase k → D = B) : False := by
          let R := S.erase k
          have hRS : R ⊆ S := Finset.erase_subset k S
          have hlt : R.card < S.card := shorter k hk
          have hz := (recurs R hRS hlt).mpr ⟨B, hB, hkeep⟩
          have sub : B ⊆ down (A ∪ R) := by
            intro a ha
            have haR : a ∈ R := hkeep ha
            have hd := Finset.erase_subset a R
            refine Finset.mem_filter.mpr ⟨Finset.mem_union_right A haR, ?_⟩
            rw [trim R (hRS.trans hS) a haR, hz]
            intro hfalse
            obtain ⟨D, hD, hDR⟩ := (recurs _ (hd.trans hRS)
              (lt_of_le_of_lt (Finset.card_le_card hd) hlt)).mp hfalse
            have eqD := uniq D hD (hDR.trans hd)
            have haD : a ∈ D := eqD.symm ▸ ha
            exact (Finset.mem_erase.mp (hDR haD)).1 rfl
          have hka : k ∉ A := fun ha => Finset.disjoint_left.mp hAT ha (hS hk)
          have nk : k ∉ A ∪ R := by simp [R, hka]
          have ins : insert k (A ∪ R) = A ∪ S := by
            ext z
            simp only [R, Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
            grind
          have hkup : k ∈ up (A ∪ R) :=
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, nk⟩,
              by rw [ins, he, hz]; decide⟩
          have hp : 0 < (up (A ∪ R)).card := Finset.card_pos.mpr ⟨k, hkup⟩
          have hc := Finset.card_le_card sub
          have hsB := pairs B hB
          have hr := cap (A ∪ R)
          simp only [hz, Bool.false_eq_true, ite_false] at hr
          omega
        have hsB := pairs B hB
        obtain ⟨j, hj, hjB⟩ := outside (R := S) (B := B) (by
          intro h
          have := Finset.card_le_card h
          omega)
        by_cases three : S.card ≤ 3
        · have hsR : (S.erase j).card = 2 := by rw [Finset.card_erase_of_mem hj]; omega
          have hBR := keep hBS hjB
          have eqB : B = S.erase j := Finset.eq_of_subset_of_card_le hBR (by omega)
          apply unique_impossible j hj hBR
          intro D hD hDR
          have hsz := pairs D hD
          exact (Finset.eq_of_subset_of_card_le hDR (by omega)).trans eqB.symm
        obtain ⟨c, hcS, hcd⟩ := outside (R := S) (B := down (A ∪ S)) (by
          intro h
          have := Finset.card_le_card h
          omega)
        have center (D : Finset I) (hD : D ∈ E) (hDS : D ⊆ S) : c ∈ D := by
          by_contra hn
          exact hcd (sensitive c hcS D hD hDS hn)
        by_cases another : ∃ C ∈ E, C ⊆ S ∧ C ≠ B
        · obtain ⟨C, hC, hCS, hCB⟩ := another
          have hsC := pairs C hC
          have hcB := center B hB hBS
          have hcC := center C hC hCS
          have sub : S.erase c ⊆ down (A ∪ S) := by
            intro k hk
            obtain ⟨hne, hkS⟩ := Finset.mem_erase.mp hk
            by_cases hkb : k ∈ B
            · apply sensitive k hkS C hC hCS
              intro hkc
              have both (D : Finset I) (hkd : k ∈ D) (hcd' : c ∈ D)
                  (hsd : D.card = 2) : ({k,c} : Finset I) = D := by
                apply Finset.eq_of_subset_of_card_le
                · intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                · simp [hsd, hne]
              exact hCB ((both C hkc hcC hsC).symm.trans (both B hkb hcB hsB))
            · exact sensitive k hkS B hB hBS hkb
          have hc := Finset.card_le_card sub
          rw [Finset.card_erase_of_mem hcS] at hc
          have four : S.card = 4 := by omega
          let F := E.filter fun D => D ⊆ S
          by_cases big : 3 ≤ F.card
          · have hz := stars S hS four big ⟨c, hcS, center⟩
            simp [he] at hz
          · obtain ⟨a, haC, hanB⟩ := outside (R := C) (B := B) (by
              intro h
              exact hCB (Finset.eq_of_subset_of_card_le h (by omega)))
            apply unique_impossible a (hCS haC) (keep hBS hanB)
            intro D hD hDR
            have hDC : D ≠ C := by
              rintro rfl
              exact (Finset.mem_erase.mp (hDR haC)).1 rfl
            by_contra hDB
            have hDF : D ∈ F := Finset.mem_filter.mpr
              ⟨hD, hDR.trans (Finset.erase_subset _ _)⟩
            have hBF : B ∈ F := Finset.mem_filter.mpr ⟨hB, hBS⟩
            have hCF : C ∈ F := Finset.mem_filter.mpr ⟨hC, hCS⟩
            have hsub : ({D,C,B} : Finset (Finset I)) ⊆ F := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            have hcard := Finset.card_le_card hsub
            have hthree : ({D,C,B} : Finset (Finset I)).card = 3 := by
              simp [hDC, hDB, hCB]
            omega
        · apply unique_impossible j hj (keep hBS hjB)
          intro D hD hDR
          by_contra hn
          exact another ⟨D, hD, hDR.trans (Finset.erase_subset j S), hn⟩
```
