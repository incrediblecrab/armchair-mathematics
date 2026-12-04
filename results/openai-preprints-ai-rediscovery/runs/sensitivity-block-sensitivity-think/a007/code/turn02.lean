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

-- library carried over from sensitivity-block-sensitivity-v3-r1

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

-- from e02/library/l00
namespace Problem

noncomputable def orbitQueryCell {I : Type} [Fintype I]
    (x : I → Bool) (T : Finset I) (c : Bool) :
    Finset ((I → Bool) → Bool) := by
  classical
  exact Finset.univ.filter fun g =>
    g x = c ∧ ∀ i ∈ T, g (flip x {i}) ≠ g x

theorem orbitQuery_cutoff {I : Type} [Fintype I]
    (s : ℕ) (w : ((I → Bool) → Bool) → ℝ)
    (hw : ∀ g, 0 ≤ w g)
    (budget : ∀ (x : I → Bool) (T : Finset I), T.card = s → ∀ c : Bool,
      (∑ g ∈ orbitQueryCell x T c,
        w g * ((sensitivityAt g x : ℝ) - (s : ℝ))) ≤ 0) :
    ∀ f, 0 < w f → sensitivity f ≤ s := by
  classical
  intro f hf
  unfold sensitivity
  apply Finset.sup_le
  intro x _
  by_contra! hbad
  let U : Finset I := Finset.univ.filter fun i => f (flip x {i}) ≠ f x
  have hsize : s ≤ U.card := by
    change s ≤ sensitivityAt f x
    exact hbad.le
  obtain ⟨T, hTU, hcard⟩ := Finset.exists_subset_card_eq hsize
  have mem_cell (g : (I → Bool) → Bool) :
      g ∈ orbitQueryCell x T (f x) ↔
        g x = f x ∧ ∀ i ∈ T, g (flip x {i}) ≠ g x := by
    simp only [orbitQueryCell, Finset.mem_filter, Finset.mem_univ, true_and]
  have hfc : f ∈ orbitQueryCell x T (f x) := by
    refine (mem_cell f).mpr ⟨rfl, ?_⟩
    intro i hi
    have hu : i ∈ U := hTU hi
    exact (Finset.mem_filter.mp hu).2
  have hmin (g : (I → Bool) → Bool) (hg : g ∈ orbitQueryCell x T (f x)) :
      s ≤ sensitivityAt g x := by
    rw [← hcard]
    unfold sensitivityAt
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_cell g).mp hg).2 i hi⟩
  have hnon (g : (I → Bool) → Bool) (hg : g ∈ orbitQueryCell x T (f x)) :
      0 ≤ w g * ((sensitivityAt g x : ℝ) - (s : ℝ)) := by
    apply mul_nonneg (hw g) (sub_nonneg.mpr ?_)
    exact_mod_cast hmin g hg
  have hpos : 0 < w f * ((sensitivityAt f x : ℝ) - (s : ℝ)) := by
    apply mul_pos hf (sub_pos.mpr ?_)
    exact_mod_cast hbad
  exact (not_lt_of_ge (budget x T hcard (f x)))
    (lt_of_lt_of_le hpos (Finset.single_le_sum hnon hfc))

end Problem

-- from e04/library/l00
namespace Problem

theorem seven_cycle_budget_contra (p q u v : ℝ)
    (hs : 18 * p ≤ 2) (hp : 18 * (1 - q) ≤ 2)
    (hss : 4 * (q - p) + 15 * (u - p) ≤ 4 * (1 - p))
    (hps : 2 * (q - p) + 15 * (q - v) ≤ 4 * q)
    (hsss : 6 * (v - u) ≤ 4 * (1 - u)) : False := by
  linarith only [hs, hp, hss, hps, hsss]

end Problem

namespace GuardCharge

variable {I : Type} [DecidableEq I]

/-- Only the rejecting half of the weighted `(L,q) = (3,2)` budget. -/
def RejectCap (f : Finset I → Bool) : Prop :=
  ∀ S, f S = false → ∀ D U : Finset I,
    (∀ i ∈ D, i ∈ S ∧ f (S.erase i) = true) →
    (∀ i ∈ U, i ∉ S ∧ f (insert i S) = true) →
    2 * D.card + U.card ≤ 3

def guards (f : Finset I → Bool) (E A : Finset I) : Finset I :=
  E.filter fun i => f (insert i A) = false

private theorem self_disjoint {f : Finset I → Bool} {E A : Finset I}
    (ha : f A = true) : Disjoint A (guards f E A) := by
  apply Finset.disjoint_left.mpr
  intro i hi hg
  have hh := (Finset.mem_filter.mp hg).2
  rw [Finset.insert_eq_of_mem hi, ha] at hh
  cases hh

private theorem first_reject {f : Finset I → Bool} {A T : Finset I}
    (hat : A ⊆ T) (ht : f T = false) :
    ∃ V, A ⊆ V ∧ V ⊆ T ∧ f V = false ∧
      ∀ i ∈ V \ A, f (V.erase i) = true := by
  classical
  let F := T.powerset.filter fun V => A ⊆ V ∧ f V = false
  have hmem {V : Finset I} : V ∈ F ↔ V ⊆ T ∧ A ⊆ V ∧ f V = false := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
  have hF : F.Nonempty := ⟨T, hmem.mpr ⟨fun _ h => h, hat, ht⟩⟩
  obtain ⟨V, hv, hmin⟩ :=
    Finset.exists_min_image F (fun V : Finset I => V.card) hF
  obtain ⟨hvt, hav, hz⟩ := hmem.mp hv
  refine ⟨V, hav, hvt, hz, ?_⟩
  intro i hi
  obtain ⟨hiv, hia⟩ := Finset.mem_sdiff.mp hi
  cases he : f (V.erase i) with
  | true => rfl
  | false =>
    have hae : A ⊆ V.erase i := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨fun h => hia (h ▸ hj), hav hj⟩
    have hm := hmem.mpr ⟨(Finset.erase_subset _ _).trans hvt, hae, he⟩
    exact ((not_lt_of_ge (hmin _ hm)) (Finset.card_erase_lt_of_mem hiv)).elim

theorem positive_face {f : Finset I → Bool} (cap : RejectCap f)
    {A T E : Finset I} (ha : f A = true) (hat : A ⊆ T) (hte : T ⊆ E)
    (hd : Disjoint T (guards f E A)) : f T = true := by
  classical
  cases ht : f T with
  | true => rfl
  | false =>
    obtain ⟨V, hav, hvt, hz, hdel⟩ := first_reject hat ht
    have hb := cap V hz (V \ A) ∅
      (fun i hi => ⟨(Finset.mem_sdiff.mp hi).1, hdel i hi⟩) (by simp)
    simp only [Finset.card_empty, Nat.add_zero] at hb
    have hun : (V \ A) ∪ A = V := by
      ext i
      by_cases hi : i ∈ A
      · simp [hi, hav hi]
      · simp [hi]
    have hn : (V \ A).Nonempty := by
      by_contra hem
      have he := Finset.not_nonempty_iff_eq_empty.mp hem
      rw [he, Finset.empty_union] at hun
      rw [← hun, ha] at hz
      cases hz
    have hp := Finset.card_pos.mpr hn
    have hcard : (V \ A).card = 1 := by omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    rw [hi] at hun
    have he : insert i A = V := by simpa using hun
    have hiv : i ∈ V := he ▸ Finset.mem_insert_self i A
    have hig : i ∈ guards f E A :=
      Finset.mem_filter.mpr ⟨hte (hvt hiv), by simpa only [he] using hz⟩
    exact (Finset.disjoint_left.mp hd (hvt hiv) hig).elim

/-- Each blocking coordinate gives a dual certificate. Its positive literals
are just the original endpoint and the chosen guard. The number of negative
literals is at most the number of guards, independently of the dimension. -/
theorem dual_certificate {f : Finset I → Bool} (cap : RejectCap f)
    {A E : Finset I} (hae : A ⊆ E) (ha : f A = true) {g : I}
    (hg : g ∈ guards f E A) :
    ∃ K : Finset I, K ⊆ E ∧ Disjoint (insert g A) K ∧
      K.card ≤ (guards f E A).card ∧
      ∀ T : Finset I, insert g A ⊆ T → T ⊆ E → Disjoint T K → f T = false := by
  classical
  let G := guards f E A
  let B := insert g A
  let E' := E \ G.erase g
  have hge : g ∈ E := (Finset.mem_filter.mp hg).1
  have hga : g ∉ A := fun h => Finset.disjoint_left.mp (self_disjoint ha) h hg
  have hbe : B ⊆ E' := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h
    · exact Finset.mem_sdiff.mpr ⟨hge, Finset.notMem_erase _ _⟩
    · refine Finset.mem_sdiff.mpr ⟨hae h, ?_⟩
      intro hh
      exact Finset.disjoint_left.mp (self_disjoint ha) h (Finset.mem_erase.mp hh).2
  have hzB : f B = false := (Finset.mem_filter.mp hg).2
  have plane (V : Finset I) (hbv : B ⊆ V) (hve : V ⊆ E') :
      f (V.erase g) = true := by
    apply positive_face cap ha
    · intro i hi
      exact Finset.mem_erase.mpr ⟨fun h => hga (h ▸ hi),
        hbv (Finset.mem_insert_of_mem hi)⟩
    · intro i hi
      exact (Finset.mem_sdiff.mp (hve (Finset.mem_erase.mp hi).2)).1
    · apply Finset.disjoint_left.mpr
      intro i hi hh
      obtain ⟨hne, hiv⟩ := Finset.mem_erase.mp hi
      exact (Finset.mem_sdiff.mp (hve hiv)).2 (Finset.mem_erase.mpr ⟨hne, hh⟩)
  let F := E'.powerset.filter fun V => B ⊆ V ∧ f V = false
  have hmem {V : Finset I} : V ∈ F ↔ V ⊆ E' ∧ B ⊆ V ∧ f V = false := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
  have hF : F.Nonempty := ⟨B, hmem.mpr ⟨hbe, fun _ h => h, hzB⟩⟩
  obtain ⟨Z, hm, hmax⟩ :=
    Finset.exists_max_image F (fun V : Finset I => V.card) hF
  obtain ⟨hze, hbz, hz⟩ := hmem.mp hm
  have hgz : g ∈ Z := hbz (Finset.mem_insert_self _ _)
  have hmaxadd (i : I) (hi : i ∈ E' \ Z) : f (insert i Z) = true := by
    obtain ⟨hie, hiz⟩ := Finset.mem_sdiff.mp hi
    cases hv : f (insert i Z) with
    | true => rfl
    | false =>
      have hm' := hmem.mpr ⟨Finset.insert_subset hie hze,
        fun j hj => Finset.mem_insert_of_mem (hbz hj), hv⟩
      have hc := hmax _ hm'
      simp only [Finset.card_insert_of_notMem hiz] at hc
      omega
  have hb := cap Z hz {g} (E' \ Z)
    (by simpa only [Finset.mem_singleton, forall_eq] using And.intro hgz (plane Z hbz hze))
    (fun i hi => ⟨(Finset.mem_sdiff.mp hi).2, hmaxadd i hi⟩)
  simp only [Finset.card_singleton] at hb
  have cover : E \ Z ⊆ G.erase g ∪ (E' \ Z) := by
    intro i hi
    obtain ⟨hie, hiz⟩ := Finset.mem_sdiff.mp hi
    by_cases h : i ∈ G.erase g
    · exact Finset.mem_union.mpr (Or.inl h)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hie, h⟩, hiz⟩))
  have hk : (E \ Z).card ≤ G.card := by
    have hc := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    have hgg : g ∈ G := hg
    rw [Finset.card_erase_of_mem hgg] at hc
    have hp := Finset.card_pos.mpr (show G.Nonempty from ⟨g, hgg⟩)
    omega
  refine ⟨E \ Z, fun _ h => (Finset.mem_sdiff.mp h).1,
    Finset.disjoint_left.mpr (fun _ hi hh => (Finset.mem_sdiff.mp hh).2 (hbz hi)),
    hk, ?_⟩
  intro T hbt hte hd
  have htz : T ⊆ Z := by
    intro i hi
    by_contra hn
    exact Finset.disjoint_left.mp hd hi (Finset.mem_sdiff.mpr ⟨hte hi, hn⟩)
  cases ht : f T with
  | false => rfl
  | true =>
    obtain ⟨V, htv, hvz, hv, hdel⟩ := first_reject htz hz
    have hn : ¬ V ⊆ T := by
      intro h
      rw [Finset.Subset.antisymm h htv, ht] at hv
      cases hv
    obtain ⟨i, hiv, hit⟩ : ∃ i ∈ V, i ∉ T := by
      by_contra! hh
      exact hn hh
    have hgt : g ∈ T := hbt (Finset.mem_insert_self _ _)
    have hig : i ≠ g := fun he => hit (he ▸ hgt)
    have hdg := plane V (hbt.trans htv) (hvz.trans hze)
    have hdi := hdel i (Finset.mem_sdiff.mpr ⟨hiv, hit⟩)
    have hc := cap V hv {i, g} ∅ (by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨hiv, hdi⟩
      · obtain rfl := Finset.mem_singleton.mp hj
        exact ⟨htv hgt, hdg⟩) (by simp)
    simp [hig] at hc

/-- Packing-search cut: every positive row pays either a coordinate in a
small transversal or a guard charge on `insert g A`. It applies again after
freezing coordinates to zero, simply by shrinking `E`. -/
theorem guard_charge_cut {f : Finset I → Bool} (cap : RejectCap f)
    {A E : Finset I} (hae : A ⊆ E) (ha : f A = true) {g : I}
    (hg : g ∈ guards f E A) :
    ∃ K : Finset I, K.card ≤ (guards f E A).card ∧
      ∀ R ⊆ E, f R = true →
        ¬ Disjoint R K ∨ ¬ Disjoint (insert g A) (guards f E R) := by
  classical
  obtain ⟨K, _, hbk, hcard, hneg⟩ := dual_certificate cap hae ha hg
  refine ⟨K, hcard, ?_⟩
  intro R hre hr
  by_contra! h
  let T := insert g A ∪ R
  have hte : T ⊆ E := Finset.union_subset
    (Finset.insert_subset (Finset.mem_filter.mp hg).1 hae) hre
  have hz := hneg T Finset.subset_union_left hte (Finset.disjoint_union_left.mpr ⟨hbk, h.1⟩)
  have hp := positive_face cap hr (show R ⊆ T from Finset.subset_union_right) hte
    (Finset.disjoint_union_left.mpr ⟨h.2, self_disjoint hr⟩)
  rw [hp] at hz
  cases hz

end GuardCharge



end Problem
