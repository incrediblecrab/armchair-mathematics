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

namespace MS
noncomputable section
set_option linter.unusedSectionVars false

variable {I : Type} [Fintype I]

def Pack (f : (I → Bool) → Bool) (x : I → Bool) (H : Finset (Finset I)) : Prop :=
  (∀ A ∈ H, ∀ B ∈ H, A ≠ B → Disjoint A B) ∧
  (∀ B ∈ H, B.Nonempty ∧ f (flip x B) ≠ f x)

def cost (H : Finset (Finset I)) : ℕ := ∑ A ∈ H, A.card

def Opt (f : (I → Bool) → Bool) (x : I → Bool) (H : Finset (Finset I)) : Prop :=
  Pack f x H ∧ ∀ y K, Pack f y K → K.card = H.card → cost H ≤ cost K

def ones (H : Finset (Finset I)) : Finset (Finset I) := H.filter fun A => A.card = 1
def twos (H : Finset (Finset I)) : Finset (Finset I) := H.filter fun A => A.card = 2
def singles (H : Finset (Finset I)) : Finset I := (ones H).biUnion id
def extDir (f : (I → Bool) → Bool) (x : I → Bool) (A : Finset I) : Finset I :=
  (Finset.univ.filter fun i => f (flip (flip x A) {i}) ≠ f (flip x A)) \ A

variable {f : (I → Bool) → Bool} {x : I → Bool} {H : Finset (Finset I)}

theorem exists_pack {b : ℕ} (hb : 0 < b) (hbs : b ≤ blockSensitivity f) :
    ∃ x H, Pack f x H ∧ H.card = b := by
  by_contra hn
  have hl : blockSensitivity f ≤ b - 1 := by
    unfold blockSensitivity
    apply Finset.sup_le
    intro x _
    unfold blockSensitivityAt
    apply Finset.sup_le
    intro H _
    split_ifs with h
    · by_contra! hbig
      have hh : b ≤ H.card := by omega
      obtain ⟨K, hKH, hK⟩ := Finset.exists_subset_card_eq hh
      exact hn ⟨x, K, ⟨fun A hA B hB => h.1 A (hKH hA) B (hKH hB),
        fun B hB => h.2 B (hKH hB)⟩, hK⟩
    · omega
  omega

theorem exists_opt {b : ℕ} (hb : 0 < b) (hbs : b ≤ blockSensitivity f) :
    ∃ x H, Opt f x H ∧ H.card = b := by
  let Q := fun n : ℕ => ∃ x H, Pack f x H ∧ H.card = b ∧ cost H = n
  have hex : ∃ n, Q n := by
    obtain ⟨x,H,h,hc⟩ := exists_pack hb hbs
    exact ⟨cost H, x, H, h, hc, rfl⟩
  obtain ⟨x,H,h,hc,hN⟩ := Nat.find_spec hex
  refine ⟨x,H,⟨h,?_⟩,hc⟩
  intro y K hK hk
  rw [hN]
  exact Nat.find_min' hex ⟨y,K,hK,hk.trans hc,rfl⟩

theorem Fempty (x : I → Bool) : flip x ∅ = x := by funext i; simp [flip]

theorem Fcomm (x : I → Bool) (A : Finset I) (i : I) :
    flip (flip x {i}) A = flip (flip x A) {i} := by
  funext j
  by_cases h : j = i
  · subst j
    by_cases k : i ∈ A <;> simp [flip, k]
  · simp [flip, h]

theorem Ferase (x : I → Bool) {A : Finset I} {i : I} (hi : i ∈ A) :
    flip (flip x A) {i} = flip x (A.erase i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flip, hi]
  · simp [flip, h]

theorem Fback (x : I → Bool) {A : Finset I} {i : I} (hi : i ∈ A) :
    flip (flip x {i}) (A.erase i) = flip x A := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flip, hi]
  · simp [flip, h]

theorem no_shorter (O : Opt f x H) {B C : Finset I} (hB : B ∈ H) (hCB : C ⊆ B)
    (hlt : C.card < B.card) (y : I → Bool)
    (rest : ∀ A ∈ H.erase B, f (flip y A) ≠ f y) : f (flip y C) = f y := by
  by_contra hs
  have hn : C.Nonempty := by
    by_contra he
    have := Finset.not_nonempty_iff_eq_empty.mp he
    subst C
    exact hs (congrArg f (Fempty y))
  have hd {A : Finset I} (hA : A ∈ H.erase B) : Disjoint C A := by
    obtain ⟨hne, ha⟩ := Finset.mem_erase.mp hA
    exact (O.1.1 B hB A ha hne.symm).mono_left hCB
  have hfresh : C ∉ H.erase B := by
    intro hc
    obtain ⟨i,hi⟩ := hn
    exact Finset.disjoint_left.mp (hd hc) hi hi
  let K := insert C (H.erase B)
  have hK : Pack f y K := by
    constructor
    · intro A hA T hT hne
      by_cases ha : A = C
      · subst A
        exact hd ((Finset.mem_insert.mp hT).resolve_left (Ne.symm hne))
      · have ham := (Finset.mem_insert.mp hA).resolve_left ha
        by_cases ht : T = C
        · subst T
          exact (hd ham).symm
        · have htm := (Finset.mem_insert.mp hT).resolve_left ht
          exact O.1.1 A (Finset.mem_erase.mp ham).2 T (Finset.mem_erase.mp htm).2 hne
    · intro A hA
      rcases Finset.mem_insert.mp hA with he | hm
      · simpa only [he] using And.intro hn hs
      · exact ⟨(O.1.2 A (Finset.mem_erase.mp hm).2).1, rest A hm⟩
  have hc : K.card = H.card := by
    rw [show K = insert C (H.erase B) from rfl, Finset.card_insert_of_notMem hfresh]
    exact Finset.card_erase_add_one hB
  have ho := O.2 y K hK hc
  have h1 : cost H = B.card + cost (H.erase B) := by
    calc
      cost H = cost (insert B (H.erase B)) := congrArg cost (Finset.insert_erase hB).symm
      _ = _ := by simp [cost]
  have h2 : cost K = C.card + cost (H.erase B) := by simp [K, cost, hfresh]
  omega

theorem subminimal (O : Opt f x H) {B C : Finset I} (hB : B ∈ H) (hCB : C ⊆ B)
    (hlt : C.card < B.card) : f (flip x C) = f x :=
  no_shorter O hB hCB hlt x fun A hA => (O.1.2 A (Finset.mem_erase.mp hA).2).2

theorem exterior_cap (O : Opt f x H) {A : Finset I} (ha : A ∈ H) :
    A.card + (extDir f x A).card ≤ sensitivity f := by
  let U := Finset.univ.filter fun i => f (flip (flip x A) {i}) ≠ f (flip x A)
  have hi : A ⊆ U := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Ferase x hi, subminimal O ha (Finset.erase_subset _ _) (Finset.card_erase_lt_of_mem hi)]
    exact Ne.symm (O.1.2 A ha).2
  have hc := Finset.card_le_card hi
  have hcap : U.card ≤ sensitivity f := by
    change sensitivityAt f (flip x A) ≤ Finset.univ.sup (sensitivityAt f)
    exact Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)
  change A.card + (U \ A).card ≤ _
  rw [Finset.card_sdiff_of_subset hi]
  omega

theorem covered (O : Opt f x H) :
    H.biUnion id ⊆ singles H ∪ H.biUnion (extDir f x) := by
  intro i hi
  obtain ⟨B,hB,hi⟩ := Finset.mem_biUnion.mp hi
  change i ∈ B at hi
  by_cases h1 : B.card = 1
  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨B, Finset.mem_filter.mpr ⟨hB,h1⟩,hi⟩)
  · apply Finset.mem_union_right
    by_contra hnone
    have hpos := Finset.card_pos.mpr (O.1.2 B hB).1
    have hbase : f (flip x {i}) = f x :=
      subminimal O hB (Finset.singleton_subset_iff.mpr hi) (by simp; omega)
    have hrest (A : Finset I) (ha : A ∈ H.erase B) :
        f (flip (flip x {i}) A) ≠ f (flip x {i}) := by
      obtain ⟨hne,hA⟩ := Finset.mem_erase.mp ha
      intro he
      apply hnone
      apply Finset.mem_biUnion.mpr
      refine ⟨A,hA,Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩⟩
      · rw [← Fcomm, he, hbase]
        exact Ne.symm (O.1.2 A hA).2
      · exact Finset.disjoint_left.mp (O.1.1 B hB A hA hne.symm) hi
    have he := no_shorter O hB (Finset.erase_subset i B) (Finset.card_erase_lt_of_mem hi)
      (flip x {i}) hrest
    rw [Fback x hi, hbase] at he
    exact (O.1.2 B hB).2 he

theorem support_card (h : Pack f x H) : (H.biUnion id).card = cost H := by
  apply Finset.card_biUnion
  exact h.1

theorem min_support (O : Opt f x H) :
    2 * cost H ≤ H.card * sensitivity f + (singles H).card := by
  let E := H.biUnion (extDir f x)
  let c := ∑ A ∈ H, (extDir f x A).card
  have he : E.card ≤ c := Finset.card_biUnion_le
  have h1 := (Finset.card_le_card (covered O)).trans (Finset.card_union_le _ _)
  rw [support_card O.1] at h1
  change cost H ≤ (singles H).card + E.card at h1
  have h2 : cost H + c ≤ H.card * sensitivity f := by
    calc
      _ = ∑ A ∈ H, (A.card + (extDir f x A).card) := by simp [cost,c,Finset.sum_add_distrib]
      _ ≤ ∑ _A ∈ H, sensitivity f := Finset.sum_le_sum fun A hA => exterior_cap O hA
      _ = _ := by simp
  omega

end
end MS



end Problem
