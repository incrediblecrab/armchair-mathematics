import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2


-- from e01/library/l00
abbrev S2Star := ℕ × ℕ × ℕ × ℕ

def s2Edge (v w : ℕ) : Bool :=
  [1, 2, 4, 8, 16, 32].contains (v ^^^ w)

def s2Star (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  decide (v < 64) && s2Edge v a && s2Edge v b && s2Edge v c &&
    (a != b) && (a != c) && (b != c)

def s2Agree (f : ℕ → Bool) (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  (f v == f a) || (f v == f b) || (f v == f c)

private def s2Core : List S2Star := [
  (3,2,1,7), (3,2,1,11), (3,2,1,19), (3,2,1,35),
  (6,7,14,38), (6,4,2,22), (10,11,14,42), (10,8,2,26),
  (12,13,8,4), (12,14,8,4), (12,8,4,28), (12,8,4,44),
  (14,10,6,30), (14,10,6,46), (16,18,20,48), (17,16,21,1),
  (17,19,25,49), (18,19,22,50), (18,19,26,50), (18,16,22,2),
  (20,21,28,52), (20,22,16,4), (20,22,28,52), (21,23,29,53),
  (23,19,31,7), (24,26,16,8), (25,27,29,57), (27,31,19,11),
  (28,29,24,20), (30,31,26,22), (36,37,44,52), (36,38,32,4),
  (37,39,33,45), (39,35,47,7), (45,44,47,13), (46,47,42,38),
  (48,49,32,16), (48,50,32,16), (48,52,32,16), (49,53,57,33)
]

theorem s2_noThreePairs (f : ℕ → Bool)
    (hs : ∀ p : S2Star, s2Star p = true → s2Agree f p = true)
    (hp : f 3 = true ∧ f 12 = true ∧ f 48 = true ∧
          f 1 = false ∧ f 2 = false ∧ f 4 = false ∧
          f 8 = false ∧ f 16 = false ∧ f 32 = false) : False := by
  have valid : s2Core.all s2Star = true := by decide
  have cover : s2Core.all (s2Agree f) = true := by
    exact List.all_eq_true.mpr fun p hp' => hs p (List.all_eq_true.mp valid p hp')
  clear hs valid
  simp only [s2Core, List.all_cons, List.all_nil, s2Agree] at cover
  bv_decide

namespace PS
noncomputable section
variable {I : Type} [Fintype I]

structure Profile (f : (I → Bool) → Bool) (x : I → Bool)
    (S : Finset I) (D : Finset (Finset I)) : Prop where
  singles : ∀ j ∈ S, f (flip x {j}) ≠ f x
  pairs : ∀ A ∈ D, f (flip x A) ≠ f x
  two : ∀ A ∈ D, A.card = 2
  apart : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B
  sep : ∀ A ∈ D, ∀ i ∈ A, i ∉ S

def Bound (f : (I → Bool) → Bool) (a k : ℕ) : Prop :=
  ∀ x S D, Profile f x S D → S.card = a → D.card ≤ k

end
end PS

namespace MS
noncomputable section
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I]

def Pack (f : (I → Bool) → Bool) (x : I → Bool) (H : Finset (Finset I)) : Prop :=
  (∀ A ∈ H, ∀ B ∈ H, A ≠ B → Disjoint A B) ∧
  (∀ B ∈ H, B.Nonempty ∧ f (flip x B) ≠ f x)

def cost (H : Finset (Finset I)) : ℕ := ∑ A ∈ H, A.card

def ones (H : Finset (Finset I)) : Finset (Finset I) := H.filter fun A => A.card = 1
def twos (H : Finset (Finset I)) : Finset (Finset I) := H.filter fun A => A.card = 2
def singles (H : Finset (Finset I)) : Finset I := (ones H).biUnion id

variable {f : (I → Bool) → Bool} {x : I → Bool} {H : Finset (Finset I)}

theorem small_profile (h : Pack f x H) : PS.Profile f x (singles H) (twos H) := by
  constructor
  · intro j hj
    obtain ⟨A,hA,hj⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨ha,hc⟩ := Finset.mem_filter.mp hA
    obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hc
    subst A
    have he : j = k := Finset.mem_singleton.mp hj
    subst j
    exact (h.2 _ ha).2
  · intro A hA
    exact (h.2 A (Finset.mem_filter.mp hA).1).2
  · intro A hA
    exact (Finset.mem_filter.mp hA).2
  · intro A hA B hB hn
    exact h.1 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 hn
  · intro A hA i hi hs
    obtain ⟨B,hB,hiB⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨ha,ca⟩ := Finset.mem_filter.mp hA
    obtain ⟨hb,cb⟩ := Finset.mem_filter.mp hB
    have hn : A ≠ B := by rintro rfl; omega
    exact Finset.disjoint_left.mp (h.1 A ha B hb hn) hi hiB

theorem single_count (h : Pack f x H) : (singles H).card = (ones H).card := by
  calc
    _ = ∑ A ∈ ones H, A.card := by
      apply Finset.card_biUnion
      intro A hA B hB hn
      exact h.1 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 hn
    _ = ∑ _A ∈ ones H, (1 : ℕ) := by
      exact Finset.sum_congr rfl fun _ hA => (Finset.mem_filter.mp hA).2
    _ = _ := by simp

theorem marker (H : Finset (Finset I)) (k w : ℕ) :
    (∑ A ∈ H, if A.card = k then w else 0) = (H.filter fun A => A.card = k).card * w := by
  rw [← Finset.sum_filter]
  simp

theorem cost_lower (h : Pack f x H) :
    2 * H.card ≤ cost H + (singles H).card ∧
    3 * H.card ≤ cost H + 2 * (singles H).card + (twos H).card := by
  rw [single_count h]
  have u : (∑ _A ∈ H, (2 : ℕ)) ≤
      ∑ A ∈ H, (A.card + if A.card = 1 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro A ha
    have := Finset.card_pos.mpr (h.2 A ha).1
    split_ifs <;> omega
  have v : (∑ _A ∈ H, (3 : ℕ)) ≤ ∑ A ∈ H, (A.card +
      (if A.card = 1 then 2 else 0) + (if A.card = 2 then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro A ha
    have := Finset.card_pos.mpr (h.2 A ha).1
    split_ifs <;> omega
  simp only [Finset.sum_add_distrib, marker, Finset.sum_const, nsmul_eq_mul,
    Nat.mul_one] at u v
  unfold cost ones twos
  omega

def Caps4 (f : (I → Bool) → Bool) :=
  PS.Bound f 0 15 ∧ PS.Bound f 1 13 ∧ PS.Bound f 2 11 ∧ PS.Bound f 3 9 ∧ PS.Bound f 4 6

def Caps5 (f : (I → Bool) → Bool) :=
  PS.Bound f 0 23 ∧ PS.Bound f 1 21 ∧ PS.Bound f 2 19 ∧
  PS.Bound f 3 17 ∧ PS.Bound f 4 14 ∧ PS.Bound f 5 10

theorem four_linear (h : Pack f x H) (hc : Caps4 f) (ha : (singles H).card ≤ 4) :
    5 * (singles H).card + 2 * (twos H).card ≤ 33 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hc
  have p := small_profile h
  specialize h0 _ _ _ p
  specialize h1 _ _ _ p
  specialize h2 _ _ _ p
  specialize h3 _ _ _ p
  specialize h4 _ _ _ p
  omega

theorem five_linear (h : Pack f x H) (hc : Caps5 f) (ha : (singles H).card ≤ 5) :
    2 * (singles H).card + (twos H).card ≤ 23 := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hc
  have p := small_profile h
  specialize h0 _ _ _ p
  specialize h1 _ _ _ p
  specialize h2 _ _ _ p
  specialize h3 _ _ _ p
  specialize h4 _ _ _ p
  specialize h5 _ _ _ p
  omega

theorem numeric_small {s b a d N : ℕ} (hs : s ≤ 4) (ha : a ≤ s)
    (hu : 2 * N ≤ b * s + a) (hl : 2 * b ≤ N + a) (hm : 3 * b ≤ N + 2*a + d)
    (h4 : s = 4 → 5*a + 2*d ≤ 33) : b ≤ s ^ 2 := by
  interval_cases s <;> norm_num at * <;> omega

theorem numeric_large {s a N : ℕ} (hs : 6 ≤ s) (ha : a ≤ s)
    (hl : 2 * (s ^ 2 + 1) ≤ N + a) : 68 ≤ N := by
  have hh := Nat.mul_le_mul_right s hs
  rw [pow_two] at hl
  omega

theorem pack_single_cap (h : Pack f x H) : (singles H).card ≤ sensitivity f := by
  have p := small_profile h
  have hsub : singles H ⊆ Finset.univ.filter (fun i => f (flip x {i}) ≠ f x) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.singles i hi⟩
  have hc := Finset.card_le_card hsub
  change (singles H).card ≤ sensitivityAt f x at hc
  exact hc.trans (Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x))

theorem cutoff_from_minimum
    (c4 : sensitivity f = 4 → Caps4 f) (c5 : sensitivity f = 5 → Caps5 f)
    (hchoose : ∀ b : ℕ, 0 < b → b ≤ blockSensitivity f →
      ∃ x H, Pack f x H ∧ H.card = b ∧
        2 * cost H ≤ H.card * sensitivity f + (singles H).card)
    (bad : sensitivity f ^ 2 < blockSensitivity f) :
    5 ≤ sensitivity f ∧ 55 ≤ Fintype.card I ∧
    (sensitivity f = 5 → ∃ x H, Pack f x H ∧ H.card = 26 ∧ 55 ≤ cost H ∧ cost H ≤ 67) ∧
    (6 ≤ sensitivity f → 68 ≤ Fintype.card I) := by
  obtain ⟨x,H,h,hb,hu⟩ := hchoose (sensitivity f ^ 2 + 1) (by omega) (by omega)
  have ha := pack_single_cap h
  obtain ⟨hl,hm⟩ := cost_lower h
  have hn : cost H ≤ Fintype.card I := by
    have he : (H.biUnion id).card = cost H := Finset.card_biUnion h.1
    rw [← he]
    exact Finset.card_le_univ _
  have hs : 5 ≤ sensitivity f := by
    by_contra! hsmall
    have he := numeric_small (s := sensitivity f) (by omega) ha hu hl hm
      (fun hh => four_linear h (c4 hh) (by omega))
    omega
  have hfive (hh : sensitivity f = 5) : H.card = 26 ∧ 55 ≤ cost H ∧ cost H ≤ 67 := by
    have hd := five_linear h (c5 hh) (by omega)
    rw [hh] at hb hu ha
    norm_num at hb
    omega
  have hlarge (hh : 6 ≤ sensitivity f) : 68 ≤ Fintype.card I := by
    rw [hb] at hl
    exact (numeric_large hh ha hl).trans hn
  refine ⟨hs, ?_, ?_, hlarge⟩
  · by_cases hh : sensitivity f = 5
    · exact (hfive hh).2.1.trans hn
    · have := hlarge (by omega)
      omega
  · intro hh
    exact ⟨x,H,h,hfive hh⟩

end
end MS



end Problem
