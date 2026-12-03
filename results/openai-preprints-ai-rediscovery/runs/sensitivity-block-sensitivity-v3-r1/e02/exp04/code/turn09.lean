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

open scoped BigOperators

namespace DistThree

variable {I U : Type} [DecidableEq I] [Fintype U]

private theorem row_budget (P : U → Finset I)
    (hd : ∀ ⦃a b : U⦄, a ≠ b → Disjoint (P a) (P b)) (D : Finset I) :
    (∑ b, (D ∩ P b).card) ≤ D.card := by
  classical
  calc
    (∑ b, (D ∩ P b).card) =
        (Finset.univ.biUnion fun b => D ∩ P b).card := by
      symm
      apply Finset.card_biUnion
      intro a _ b _ hab
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact Finset.disjoint_left.mp (hd hab)
        (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2
    _ ≤ D.card := by
      apply Finset.card_le_card
      intro i hi
      obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hi
      exact (Finset.mem_inter.mp hb).1

private theorem neg_budget (P N : U → Finset I)
    (hd : ∀ ⦃a b : U⦄, a ≠ b → Disjoint (P a) (P b))
    (hsep : ∀ ⦃a b : U⦄, a ≠ b →
      3 ≤ (N a ∩ P b).card + (N b ∩ P a).card) :
    Fintype.card U * (3 * (Fintype.card U - 1)) ≤ 2 * ∑ a, (N a).card := by
  classical
  let c : U → U → ℕ := fun a b => (N a ∩ P b).card
  have lower (a : U) : 3 * (Fintype.card U - 1) ≤ ∑ b, (c a b + c b a) := by
    calc
      _ = ∑ _b ∈ Finset.univ.erase a, (3 : ℕ) := by
        simp [Finset.card_erase_of_mem, Nat.mul_comm]
      _ ≤ ∑ b ∈ Finset.univ.erase a, (c a b + c b a) := by
        apply Finset.sum_le_sum
        intro b hb
        exact hsep (Finset.mem_erase.mp hb).1.symm
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intros
        exact Nat.zero_le _
  have upper : (∑ a, ∑ b, c a b) ≤ ∑ a, (N a).card :=
    Finset.sum_le_sum fun a _ => row_budget P hd (N a)
  have swap : (∑ a, ∑ b, c b a) = ∑ b, ∑ a, c b a := Finset.sum_comm
  calc
    _ = ∑ _a : U, 3 * (Fintype.card U - 1) := by simp
    _ ≤ ∑ a, ∑ b, (c a b + c b a) := Finset.sum_le_sum fun a _ => lower a
    _ = (∑ a, ∑ b, c a b) + (∑ b, ∑ a, c b a) := by
      simp only [Finset.sum_add_distrib]
      rw [swap]
    _ ≤ (∑ a, (N a).card) + (∑ a, (N a).card) := Nat.add_le_add upper upper
    _ = _ := by omega

private theorem width_count (P N : U → Finset I) (q : ℕ)
    (hd : ∀ ⦃a b : U⦄, a ≠ b → Disjoint (P a) (P b))
    (hsep : ∀ ⦃a b : U⦄, a ≠ b →
      3 ≤ (N a ∩ P b).card + (N b ∩ P a).card)
    (hp : ∀ a, 1 ≤ (P a).card)
    (hw : ∀ a, (P a).card + (N a).card ≤ q) :
    3 * Fintype.card U ^ 2 + Fintype.card U ≤ 2 * Fintype.card U * q + 2 := by
  classical
  have pair {a b : U} (hne : a ≠ b) : 3 ≤ (P a).card + (P b).card := by
    have h₁ : (N a ∩ P b).card ≤ (P b).card :=
      Finset.card_le_card fun _ h => (Finset.mem_inter.mp h).2
    have h₂ : (N b ∩ P a).card ≤ (P a).card :=
      Finset.card_le_card fun _ h => (Finset.mem_inter.mp h).2
    have h₃ := hsep hne
    omega
  have sumP : 2 * Fintype.card U ≤ (∑ a, (P a).card) + 1 := by
    by_cases ex : ∃ a, (P a).card = 1
    · obtain ⟨a, ha⟩ := ex
      have pt (b : U) : 2 ≤ (P b).card + (if a = b then 1 else 0) := by
        by_cases e : a = b
        · subst b
          simp [ha]
        · rw [if_neg e]
          have h := pair e
          omega
      have hsum : (∑ _b : U, (2 : ℕ)) ≤
          ∑ b, ((P b).card + (if a = b then 1 else 0)) :=
        Finset.sum_le_sum fun b _ => pt b
      simpa [Finset.sum_add_distrib, Nat.mul_comm] using hsum
    · have hsum : (∑ _b : U, (2 : ℕ)) ≤ ∑ b, (P b).card := by
        apply Finset.sum_le_sum
        intro b _
        have hn : (P b).card ≠ 1 := fun he => ex ⟨b, he⟩
        have h := hp b
        omega
      have h : 2 * Fintype.card U ≤ ∑ b, (P b).card := by
        simpa [Nat.mul_comm] using hsum
      omega
  have sumW : (∑ a, (P a).card) + (∑ a, (N a).card) ≤ Fintype.card U * q := by
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _a : U, q := Finset.sum_le_sum fun a _ => hw a
      _ = _ := by simp
  have sumN := neg_budget P N hd hsep
  cases hm : Fintype.card U with
  | zero => simp
  | succ m =>
    simp only [hm, Nat.succ_sub_one] at sumP sumW sumN
    simp only [Nat.succ_eq_add_one] at sumP sumW sumN ⊢
    nlinarith only [sumP, sumW, sumN]

def Fits (D : Finset I) (v x : I → Bool) : Prop := ∀ i ∈ D, x i = v i

private theorem other_bit : ∀ a b x : Bool, a ≠ b → x ≠ a → x = b := by decide

private theorem realizes [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    ∃ G : Finset (Finset I),
      (∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ G, B.Nonempty ∧ f (flip x B) ≠ f x) ∧
      G.card = blockSensitivityAt f x := by
  classical
  by_cases e : blockSensitivityAt f x = 0
  · exact ⟨∅, by simp, by simp, by simp [e]⟩
  by_contra hn
  have bound : blockSensitivityAt f x ≤ blockSensitivityAt f x - 1 := by
    conv_lhs => unfold blockSensitivityAt
    apply Finset.sup_le
    intro G _
    split_ifs with h
    · have ub : G.card ≤ blockSensitivityAt f x := by
        unfold blockSensitivityAt
        apply Finset.le_sup_of_le (Finset.mem_univ G)
        rw [if_pos h]
      by_cases he : G.card = blockSensitivityAt f x
      · exact (hn ⟨G, h.1, h.2, he⟩).elim
      · omega
    · exact Nat.zero_le _
  omega

theorem width_bound {T : Type} [Fintype I] (D : T → Finset I) (v : T → I → Bool)
    (f : (I → Bool) → Bool)
    (repr : ∀ y, f y = true ↔ ∃ a, Fits (D a) (v a) y)
    (gap : ∀ ⦃a b : T⦄, a ≠ b →
      3 ≤ ((D a ∩ D b).filter fun i => v a i ≠ v b i).card)
    (q : ℕ) (width : ∀ a, (D a).card ≤ q)
    (x : I → Bool) (hx : f x = false) :
    3 * blockSensitivityAt f x ^ 2 + blockSensitivityAt f x ≤
      2 * blockSensitivityAt f x * q + 2 := by
  classical
  obtain ⟨G, hd, hh, hcard⟩ := realizes f x
  have wrong (a : T) : ¬ Fits (D a) (v a) x :=
    fun ha => Bool.noConfusion (hx.symm.trans ((repr x).2 ⟨a, ha⟩))
  have hit (A : G) : ∃ a, Fits (D a) (v a) (flip x A.val) := by
    apply (repr _).mp
    simpa [hx] using (hh _ A.property).2
  choose t ht using hit
  have inj : Function.Injective t := by
    intro A B he
    by_contra hn
    have hd' := hd _ A.property _ B.property (fun e => hn (Subtype.ext e))
    apply wrong (t A)
    intro i hi
    by_cases h : i ∈ A.val
    · have h' : i ∉ B.val := Finset.disjoint_left.mp hd' h
      have hb := ht B
      rw [← he] at hb
      simpa [flip, h'] using hb i hi
    · simpa [flip, h] using ht A i hi
  let P (a : G) := (D (t a)).filter fun i => x i ≠ v (t a) i
  let N (a : G) := (D (t a)).filter fun i => x i = v (t a) i
  have pm (a : G) (i : I) : i ∈ P a ↔ i ∈ D (t a) ∧ x i ≠ v (t a) i :=
    Finset.mem_filter
  have nm (a : G) (i : I) : i ∈ N a ↔ i ∈ D (t a) ∧ x i = v (t a) i :=
    Finset.mem_filter
  have sub (a : G) : P a ⊆ a.val := by
    intro i hi
    obtain ⟨hiD, he⟩ := (pm a i).mp hi
    by_contra h
    exact he (by simpa [flip, h] using ht a i hiD)
  have pd : ∀ ⦃a b : G⦄, a ≠ b → Disjoint (P a) (P b) := by
    intro a b hn
    have h := hd _ a.property _ b.property (fun e => hn (Subtype.ext e))
    exact Finset.disjoint_left.mpr fun i hi hj =>
      Finset.disjoint_left.mp h (sub a hi) (sub b hj)
  have pne (a : G) : 1 ≤ (P a).card := by
    apply Finset.card_pos.mpr
    by_contra hn
    apply wrong (t a)
    intro i hi
    by_contra he
    exact hn ⟨i, (pm a i).mpr ⟨hi, he⟩⟩
  have sep {a b : G} (hn : a ≠ b) :
      3 ≤ (N a ∩ P b).card + (N b ∩ P a).card := by
    have incl : ((D (t a) ∩ D (t b)).filter fun i => v (t a) i ≠ v (t b) i) ⊆
        (N a ∩ P b) ∪ (N b ∩ P a) := by
      intro i hi
      obtain ⟨hiD, hab⟩ := Finset.mem_filter.mp hi
      obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hiD
      by_cases e : x i = v (t a) i
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
          ⟨(nm a i).mpr ⟨ha, e⟩, (pm b i).mpr ⟨hb, fun e' => hab (e.symm.trans e')⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨(nm b i).mpr ⟨hb, other_bit _ _ _ hab e⟩, (pm a i).mpr ⟨ha, e⟩⟩)
    exact (gap (a := t a) (b := t b) (fun e => hn (inj e))).trans
      ((Finset.card_le_card incl).trans (Finset.card_union_le _ _))
  have w (a : G) : (P a).card + (N a).card ≤ q := by
    have dis : Disjoint (P a) (N a) :=
      Finset.disjoint_left.mpr fun i hi hj => ((pm a i).mp hi).2 ((nm a i).mp hj).2
    have un : P a ∪ N a = D (t a) := by
      ext i
      rw [Finset.mem_union, pm, nm]
      tauto
    rw [← Finset.card_union_of_disjoint dis, un]
    exact width (t a)
  simpa only [Fintype.card_coe, hcard] using width_count P N q pd sep pne w

theorem sensitivity_bound {T : Type} [Fintype I] (D : T → Finset I) (v : T → I → Bool)
    (f : (I → Bool) → Bool)
    (repr : ∀ y, f y = true ↔ ∃ a, Fits (D a) (v a) y)
    (gap : ∀ ⦃a b : T⦄, a ≠ b →
      3 ≤ ((D a ∩ D b).filter fun i => v a i ≠ v b i).card)
    (q : ℕ) (hq : ∀ y, f y = true → sensitivityAt f y ≤ q)
    (x : I → Bool) (hx : f x = false) :
    3 * blockSensitivityAt f x ^ 2 + blockSensitivityAt f x ≤
      2 * blockSensitivityAt f x * q + 2 := by
  classical
  apply width_bound D v f repr gap q ?_ x hx
  intro a
  have on := (repr (v a)).2 ⟨a, fun _ _ => rfl⟩
  apply le_trans ?_ (hq _ on)
  unfold sensitivityAt
  apply Finset.card_le_card
  intro i hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, fun e => ?_⟩
  obtain ⟨b, hb⟩ := (repr _).mp (e.trans on)
  by_cases he : b = a
  · subst b
    have bad := hb i hi
    cases ev : v a i <;> simp [flip, ev] at bad
  · have incl : ((D a ∩ D b).filter fun j => v a j ≠ v b j) ⊆ ({i} : Finset I) := by
      intro j hj
      by_contra hn
      obtain ⟨hjD, hdiff⟩ := Finset.mem_filter.mp hj
      have h := hb j (Finset.mem_inter.mp hjD).2
      exact hdiff (by simpa [flip, hn] using h)
    have bad := (gap (a := a) (b := b) he.symm).trans (Finset.card_le_card incl)
    simp at bad

theorem threshold (b q : ℕ) (hb : 3 ≤ b) (h : 3 * b ^ 2 + b ≤ 2 * b * q + 2) :
    3 * b + 1 ≤ 2 * q := by
  by_contra hn
  have hq : 2 * q ≤ 3 * b := by omega
  have hm := Nat.mul_le_mul_right b hq
  nlinarith only [hb, h, hm]

end DistThree



end Problem
