```lean
namespace FiberIsolation

abbrev K := ZMod 2
abbrev Bits (k : ℕ) := Fin k → Bool

noncomputable def parity {r k : ℕ} (h : Bits r → Bits k) (b : Bits k) : K := by
  classical
  exact ∑ e : Bits r, if b = h e then 1 else 0

noncomputable def oddImage {r k : ℕ} (h : Bits r → Bits k) : Finset (Bits k) := by
  classical
  exact Finset.univ.filter fun b => parity h b = 1

theorem dichotomy (z : K) : z = 0 ∨ z = 1 := by
  fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem compress {r k : ℕ} {A : Type} [AddCommMonoid A] [Module K A]
    (h : Bits r → Bits k) (v : Bits k → A) :
    ∑ e : Bits r, v (h e) = ∑ b ∈ oddImage h, v b := by
  classical
  calc
    _ = ∑ e : Bits r, ∑ b : Bits k, (if b = h e then (1 : K) else 0) • v b := by
      simp [ite_smul]
    _ = ∑ b : Bits k, parity h b • v b := by
      rw [Finset.sum_comm]
      simp only [parity, Finset.sum_smul]
    _ = _ := by
      rw [oddImage, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      rcases dichotomy (parity h b) with hz | hz <;> simp [hz]

def slice {k : ℕ} (T : Finset (Bits k)) (i : Fin k) (w : Bool) : Finset (Bits k) :=
  T.filter fun b => b i = w

theorem split_card {k : ℕ} (T : Finset (Bits k)) (i : Fin k) (w : Bool) :
    (slice T i w).card + (slice T i (!w)).card = T.card := by
  classical
  have hd : Disjoint (slice T i w) (slice T i (!w)) := by
    apply Finset.disjoint_left.mpr
    intro b hb hb'
    have h := (Finset.mem_filter.mp hb).2
    have h' := (Finset.mem_filter.mp hb').2
    cases w <;> simp_all
  have hu : slice T i w ∪ slice T i (!w) = T := by
    ext b
    cases w <;> cases h : b i <;> simp [slice, h]
  rw [← Finset.card_union_of_disjoint hd, hu]

theorem isolate {k : ℕ} (T : Finset (Bits k)) (hT : T.Nonempty) :
    ∃ (a : Bits k) (S : Finset (Fin k)),
      a ∈ T ∧ 2 ^ S.card ≤ T.card ∧
        ∀ b ∈ T, (∀ j ∈ S, b j = a j) → b = a := by
  classical
  generalize hn : T.card = n
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    obtain ⟨a, ha⟩ := hT
    by_cases hsing : ∀ b ∈ T, b = a
    · refine ⟨a, ∅, ha, ?_, fun b hb _ => hsing b hb⟩
      have hp := Finset.card_pos.mpr (show T.Nonempty from ⟨a, ha⟩)
      simp only [Finset.card_empty, pow_zero]
      omega
    · push Not at hsing
      obtain ⟨b, hb, hba⟩ := hsing
      obtain ⟨i, hi⟩ : ∃ i, b i ≠ a i := by
        by_contra! hh
        exact hba (funext hh)
      have hbi : b i = !(a i) := by
        cases h₁ : a i <;> cases h₂ : b i <;> simp_all
      have hU : (slice T i (a i)).Nonempty :=
        ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
      have hV : (slice T i (!(a i))).Nonempty :=
        ⟨b, Finset.mem_filter.mpr ⟨hb, hbi⟩⟩
      have hsum := split_card T i (a i)
      obtain ⟨w, hw, hhalf⟩ : ∃ w : Bool,
          (slice T i w).Nonempty ∧ 2 * (slice T i w).card ≤ T.card := by
        by_cases hc : (slice T i (a i)).card ≤ (slice T i (!(a i))).card
        · exact ⟨a i, hU, by omega⟩
        · exact ⟨!(a i), hV, by omega⟩
      have hpos := Finset.card_pos.mpr hw
      have hlt : (slice T i w).card < n := by omega
      obtain ⟨c, S, hc, hp, hiso⟩ := ih (slice T i w).card hlt (slice T i w) hw rfl
      obtain ⟨hcT, hcw⟩ := Finset.mem_filter.mp hc
      refine ⟨c, insert i S, hcT, ?_, ?_⟩
      · have hstep : 2 ^ (insert i S).card ≤ 2 * 2 ^ S.card := by
          by_cases hmem : i ∈ S
          · rw [Finset.insert_eq_of_mem hmem]
            omega
          · simp [Finset.card_insert_of_notMem hmem, pow_succ, Nat.mul_comm]
        omega
      · intro z hz hagree
        apply hiso z
        · exact Finset.mem_filter.mpr
            ⟨hz, (hagree i (Finset.mem_insert_self i S)).trans hcw⟩
        · exact fun j hj => hagree j (Finset.mem_insert_of_mem hj)

noncomputable def cylinder {k : ℕ} (S : Finset (Fin k)) (a b : Bits k) : K := by
  classical
  exact if ∀ i ∈ S, b i = a i then 1 else 0

theorem odd_cylinder {r k : ℕ} (h : Bits r → Bits k) (hn : (oddImage h).Nonempty) :
    ∃ (a : Bits k) (S : Finset (Fin k)), a ∈ oddImage h ∧
      2 ^ S.card ≤ (oddImage h).card ∧ (∑ e : Bits r, cylinder S a (h e)) = 1 := by
  classical
  obtain ⟨a, S, ha, hsize, hiso⟩ := isolate _ hn
  refine ⟨a, S, ha, hsize, ?_⟩
  rw [compress]
  calc
    _ = cylinder S a a := Finset.sum_eq_single a (by
      intro b hb hba
      exact if_neg (fun hagree => hba (hiso b hb hagree))) (by simp [ha])
    _ = 1 := by simp [cylinder]

theorem odd_weight_lower {r k t : ℕ} (h : Bits r → Bits k) (hn : (oddImage h).Nonempty)
    (he : ∀ (a : Bits k) (S : Finset (Fin k)), S.card < t →
      (∑ e : Bits r, cylinder S a (h e)) = 0) :
    2 ^ t ≤ (oddImage h).card := by
  obtain ⟨a, S, _, hs, hone⟩ := odd_cylinder h hn
  have hcard : t ≤ S.card := by
    by_contra! hlt
    exact zero_ne_one ((he a S hlt).symm.trans hone)
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hcard).trans hs

end FiberIsolation
```
