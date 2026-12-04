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

namespace GuardPeel

variable {I J : Type} [DecidableEq I] [DecidableEq J]

def Hit (A B : Finset I) : Prop := ∃ i ∈ A, i ∈ B

private theorem hit_mono {A B C : Finset I} (h : B ⊆ C) :
    Hit A B → Hit A C := fun ⟨i, hi, hj⟩ => ⟨i, hi, h hj⟩

private theorem count_hits (X : Finset J) (B : J → Finset I) (d : ℕ)
    (load : ∀ i, (X.filter fun j => i ∈ B j).card ≤ d) (S : Finset I) :
    (X.filter fun j => Hit (B j) S).card ≤ S.card * d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Hit]
  | @insert i S hi ih =>
    have sub : (X.filter fun j => Hit (B j) (insert i S)) ⊆
        (X.filter fun j => i ∈ B j) ∪ (X.filter fun j => Hit (B j) S) := by
      intro j hj
      obtain ⟨hjX, k, hk, hki⟩ := Finset.mem_filter.mp hj
      rcases Finset.mem_insert.mp hki with e | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjX, e ▸ hk⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjX, k, hk, h⟩)
    have hc := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul]
    have hl := load i
    omega

set_option maxHeartbeats 2000000 in
theorem guard_class_packing (X : Finset J) (B G : J → Finset I)
    (d k c m : ℕ)
    (load : ∀ i, (X.filter fun j => i ∈ B j).card ≤ d)
    (apart : ∀ j ∈ X, Disjoint (B j) (G j))
    (rank : ∀ j ∈ X, (G j).card ≤ k)
    (fiber : ∀ H : Finset I, (X.filter fun j => G j = H).card ≤ m)
    (cut : ∀ a ∈ X, ∀ i ∈ G a, ∃ K : Finset I, K.card ≤ c ∧
      ∀ j ∈ X, Hit (B j) K ∨ Hit (B a) (G j) ∨ i ∈ G j) :
    X.card ≤ m + (c + 1) * k * d := by
  classical
  have small_load (Y : Finset J) (hY : Y ⊆ X) (i : I) :
      (Y.filter fun j => i ∈ B j).card ≤ d := by
    apply (Finset.card_le_card ?_).trans (load i)
    intro j hj
    exact Finset.mem_filter.mpr ⟨hY (Finset.mem_filter.mp hj).1,
      (Finset.mem_filter.mp hj).2⟩
  have collect (a : J) (ha : a ∈ X) (S : Finset I) (hS : S ⊆ G a) :
      ∃ K : Finset I, K.card ≤ S.card * c ∧ ∀ j ∈ X,
        ¬ Hit (B j) K → ¬ Hit (B a) (G j) → S ⊆ G j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨∅, by simp, fun _ _ _ _ => Finset.empty_subset _⟩
    | @insert i S hi ih =>
      obtain ⟨K, hK, good⟩ := ih (fun _ hx => hS (Finset.mem_insert_of_mem hx))
      obtain ⟨T, hT, goodi⟩ := cut a ha i (hS (Finset.mem_insert_self _ _))
      refine ⟨K ∪ T, ?_, ?_⟩
      · have hu := Finset.card_union_le K T
        rw [Finset.card_insert_of_notMem hi, Nat.add_mul]
        omega
      · intro j hj hn hg
        have hnK : ¬ Hit (B j) K := fun h => hn (hit_mono Finset.subset_union_left h)
        have hnT : ¬ Hit (B j) T := fun h => hn (hit_mono Finset.subset_union_right h)
        exact Finset.insert_subset ((goodi j hj).resolve_left hnT |>.resolve_left hg)
          (good j hj hnK hg)
  have aux (n : ℕ) : ∀ Y : Finset J, Y ⊆ X → ∀ H : Finset I,
      (∀ j ∈ Y, H ⊆ G j) → (∀ j ∈ Y, (G j \ H).card ≤ n) →
      Y.card ≤ m + (c + 1) * n * d := by
    induction n using Nat.strong_induction_on with
    | ind n rec =>
      intro Y hY H shared size
      let F := Y.filter fun j => (G j \ H).Nonempty
      have fsub : F ⊆ Y := Finset.filter_subset _ _
      by_cases existsGuard : F.Nonempty
      · let inCost (a : J) := (Y.filter fun j => Hit (B a) (G j \ H)).card
        have balance : (∑ a ∈ F, inCost a) ≤ ∑ a ∈ F, (G a \ H).card * d := by
          calc
            _ = ∑ j ∈ Y, (F.filter fun a => Hit (B a) (G j \ H)).card := by
              simp only [inCost, Finset.card_eq_sum_ones, Finset.sum_filter]
              rw [Finset.sum_comm]
            _ ≤ ∑ j ∈ Y, (G j \ H).card * d :=
              Finset.sum_le_sum fun j _ =>
                count_hits F B d (small_load F (fsub.trans hY)) (G j \ H)
            _ = _ := by
              simp only [F, Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro j _
              split_ifs with hn
              · rfl
              · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
        obtain ⟨a, ha, cheap⟩ : ∃ a ∈ F, inCost a ≤ (G a \ H).card * d := by
          by_contra! bad
          obtain ⟨a, ha⟩ := existsGuard
          exact (not_lt_of_ge balance) (Finset.sum_lt_sum
            (fun j hj => (bad j hj).le) ⟨a, ha, bad a ha⟩)
        let S := G a \ H
        have hay := fsub ha
        have hax := hY hay
        have spos : 0 < S.card := Finset.card_pos.mpr (Finset.mem_filter.mp ha).2
        have sle : S.card ≤ n := size a hay
        obtain ⟨K, hK, good⟩ := collect a hax S (fun _ hi => (Finset.mem_sdiff.mp hi).1)
        let Z := Y.filter fun j => S ⊆ G j
        have zsub : Z ⊆ Y := Finset.filter_subset _ _
        have cover : Y ⊆ Z ∪ (Y.filter fun j => Hit (B j) K) ∪
            (Y.filter fun j => Hit (B a) (G j \ H)) := by
          intro j hj
          by_cases h : Hit (B a) (G j \ H)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, h⟩)
          apply Finset.mem_union_left
          by_cases h' : Hit (B j) K
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, h'⟩)
          apply Finset.mem_union_left
          refine Finset.mem_filter.mpr ⟨hj, good j (hY hj) h' ?_⟩
          rintro ⟨i, hi, hig⟩
          exact h ⟨i, hi, Finset.mem_sdiff.mpr ⟨hig, fun hin =>
            Finset.disjoint_left.mp (apart a hax) hi (shared a hay hin)⟩⟩
        have zshared (j : J) (hj : j ∈ Z) : H ∪ S ⊆ G j :=
          Finset.union_subset (shared j (zsub hj)) (Finset.mem_filter.mp hj).2
        have zsize (j : J) (hj : j ∈ Z) : (G j \ (H ∪ S)).card ≤ n - S.card := by
          have sub : S ⊆ G j \ H := by
            intro i hi
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hj).2 hi,
              (Finset.mem_sdiff.mp hi).2⟩
          have eqn : G j \ (H ∪ S) = (G j \ H) \ S := by
            ext i
            simp only [Finset.mem_sdiff, Finset.mem_union]
            tauto
          rw [eqn, Finset.card_sdiff_of_subset sub]
          exact Nat.sub_le_sub_right (size j (zsub hj)) _
        have hz := rec (n - S.card) (by omega) Z (zsub.trans hY) (H ∪ S) zshared zsize
        have charged := (count_hits Y B d (small_load Y hY) K).trans
          (Nat.mul_le_mul_right d hK)
        have hcover := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
        have hu := Finset.card_union_le Z (Y.filter fun j => Hit (B j) K)
        change (Y.filter fun j => Hit (B a) (G j \ H)).card ≤ S.card * d at cheap
        have hrem := Nat.sub_add_cancel sle
        calc
          Y.card ≤ (m + (c + 1) * (n - S.card) * d) + S.card * c * d + S.card * d := by
            omega
          _ = m + (c + 1) * n * d := by
            conv_rhs => rw [← hrem]
            ring
      · have sub : Y ⊆ X.filter fun j => G j = H := by
          intro j hj
          refine Finset.mem_filter.mpr ⟨hY hj, Finset.Subset.antisymm ?_ (shared j hj)⟩
          intro i hi
          by_contra h
          exact existsGuard ⟨j, Finset.mem_filter.mpr
            ⟨hj, i, Finset.mem_sdiff.mpr ⟨hi, h⟩⟩⟩
        have hcard := (Finset.card_le_card sub).trans (fiber H)
        omega
  exact aux k X (fun _ h => h) ∅ (fun _ _ => Finset.empty_subset _)
    (fun j hj => by simpa using rank j hj)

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

private theorem positive_face {f : Finset I → Bool} (cap : RejectCap f)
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

private theorem max_zero {f : Finset I → Bool} {B E : Finset I}
    (hbe : B ⊆ E) (hzB : f B = false) :
    ∃ Z, Z ⊆ E ∧ B ⊆ Z ∧ f Z = false ∧
      ∀ i ∈ E \ Z, f (insert i Z) = true := by
  classical
  let F := E.powerset.filter fun V => B ⊆ V ∧ f V = false
  have hmem {V : Finset I} : V ∈ F ↔ V ⊆ E ∧ B ⊆ V ∧ f V = false := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
  have hF : F.Nonempty := ⟨B, hmem.mpr ⟨hbe, fun _ h => h, hzB⟩⟩
  obtain ⟨Z, hm, hmax⟩ :=
    Finset.exists_max_image F (fun V : Finset I => V.card) hF
  obtain ⟨hze, hbz, hz⟩ := hmem.mp hm
  refine ⟨Z, hze, hbz, hz, ?_⟩
  intro i hi
  obtain ⟨hie, hiz⟩ := Finset.mem_sdiff.mp hi
  cases hv : f (insert i Z) with
  | true => rfl
  | false =>
    have hm' := hmem.mpr ⟨Finset.insert_subset hie hze,
      fun j hj => Finset.mem_insert_of_mem (hbz hj), hv⟩
    have hc := hmax _ hm'
    simp only [Finset.card_insert_of_notMem hiz] at hc
    omega

/-- Apart from the *other guards of A*, there is at most one exceptional
coordinate. Keeping this coordinate separate matters for singleton rows. -/
theorem one_exception {f : Finset I → Bool} (cap : RejectCap f)
    {A E : Finset I} (hae : A ⊆ E) (ha : f A = true) {g : I}
    (hg : g ∈ guards f E A) :
    ∃ K : Finset I, K.card ≤ 1 ∧ ∀ R ⊆ E, f R = true →
      Hit R ((guards f E A).erase g) ∨ Hit R K ∨
      Hit A (guards f E R) ∨ g ∈ guards f E R := by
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
  obtain ⟨Z, hze, hbz, hz, hadd⟩ := max_zero hbe hzB
  have hgz : g ∈ Z := hbz (Finset.mem_insert_self _ _)
  have hb := cap Z hz {g} (E' \ Z)
    (by simpa only [Finset.mem_singleton, forall_eq] using And.intro hgz (plane Z hbz hze))
    (fun i hi => ⟨(Finset.mem_sdiff.mp hi).2, hadd i hi⟩)
  simp only [Finset.card_singleton] at hb
  have neg (T : Finset I) (hbt : B ⊆ T) (htz : T ⊆ Z) : f T = false := by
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
  refine ⟨E' \ Z, by omega, ?_⟩
  intro R hre hr
  by_cases ho : Hit R (G.erase g)
  · exact Or.inl ho
  right
  by_cases hk : Hit R (E' \ Z)
  · exact Or.inl hk
  right
  by_cases hA : Hit A (guards f E R)
  · exact Or.inl hA
  right
  by_contra hn
  have hrz : R ⊆ Z := by
    intro i hi
    by_contra h
    exact hk ⟨i, hi, Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hre hi, fun h' => ho ⟨i, hi, h'⟩⟩, h⟩⟩
  have bad := neg (B ∪ R) Finset.subset_union_left (Finset.union_subset hbz hrz)
  have hp := positive_face cap hr (show R ⊆ B ∪ R from Finset.subset_union_right)
    (Finset.union_subset (Finset.insert_subset hge hae) hre) (by
      apply Finset.disjoint_left.mpr
      intro i hi hig
      rcases Finset.mem_union.mp hi with h | h
      · rcases Finset.mem_insert.mp h with e | hia
        · exact hn (e ▸ hig)
        · exact hA ⟨i, hia, hig⟩
      · exact Finset.disjoint_left.mp (self_disjoint hr) h hig)
  rw [hp] at bad
  cases bad

private theorem fiber_bound (X : Finset J) (B : J → Finset I) (d : ℕ)
    {f : Finset I → Bool} (E H : Finset I) (cap : RejectCap f)
    (base : f ∅ = false) (sub : ∀ j ∈ X, B j ⊆ E)
    (pos : ∀ j ∈ X, f (B j) = true)
    (load : ∀ i, (X.filter fun j => i ∈ B j).card ≤ d) :
    (X.filter fun j => guards f E (B j) = H).card ≤ 3 * d := by
  classical
  obtain ⟨Z, hzE, _, hz, hadd⟩ := max_zero (Finset.empty_subset (E \ H)) base
  let K := (E \ H) \ Z
  have hc := cap Z hz ∅ K (by simp)
    (fun i hi => ⟨(Finset.mem_sdiff.mp hi).2, hadd i hi⟩)
  have hK : K.card ≤ 3 := by simpa using hc
  apply (Finset.card_le_card ?_).trans
    ((count_hits X B d load K).trans (Nat.mul_le_mul_right d hK))
  intro j hj
  obtain ⟨hjX, he⟩ := Finset.mem_filter.mp hj
  refine Finset.mem_filter.mpr ⟨hjX, ?_⟩
  by_contra hn
  have hdis := self_disjoint (E := E) (pos j hjX)
  rw [he] at hdis
  have hbj : B j ⊆ Z := by
    intro i hi
    by_contra hnz
    exact hn ⟨i, hi, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
      ⟨sub j hjX hi, fun h => Finset.disjoint_left.mp hdis hi h⟩, hnz⟩⟩
  have hp := positive_face cap (pos j hjX) hbj
    (show Z ⊆ E from fun _ hi => (Finset.mem_sdiff.mp (hzE hi)).1) (by
      rw [he]
      exact Finset.disjoint_left.mpr fun _ hi => (Finset.mem_sdiff.mp (hzE hi)).2)
  rw [hp] at hz
  cases hz

/-- The `(L,q) = (3,2)` search cannot yield a violating packing. Repetitions
are allowed. At a minimal accepting row every deletion costs two, so the
accepting budget gives precisely the displayed endpoint inequality. -/
set_option maxHeartbeats 3000000 in
theorem three_two_packing (X : Finset J) (B : J → Finset I) (d : ℕ)
    {f : Finset I → Bool} (E : Finset I) (cap : RejectCap f)
    (base : f ∅ = false) (sub : ∀ j ∈ X, B j ⊆ E)
    (pos : ∀ j ∈ X, f (B j) = true)
    (endpoint : ∀ j ∈ X, 2 * (B j).card + (guards f E (B j)).card ≤ 6)
    (load : ∀ i, (X.filter fun j => i ∈ B j).card ≤ d) :
    X.card ≤ 9 * d := by
  classical
  let G (j : J) := guards f E (B j)
  have apart (j : J) (hj : j ∈ X) : Disjoint (B j) (G j) := self_disjoint (pos j hj)
  have raw (a : J) (ha : a ∈ X) (i : I) (hi : i ∈ G a) :
      ∃ K : Finset I, K.card ≤ 1 ∧ ∀ j ∈ X,
        Hit (B j) ((G a).erase i) ∨ Hit (B j) K ∨ Hit (B a) (G j) ∨ i ∈ G j := by
    obtain ⟨K, hk, h⟩ := one_exception cap (sub a ha) (pos a ha) hi
    exact ⟨K, hk, fun j hj => h (B j) (sub j hj) (pos j hj)⟩
  by_cases low : ∀ j ∈ X, (G j).card ≤ 2
  · have cut (a : J) (ha : a ∈ X) (i : I) (hi : i ∈ G a) :
        ∃ K : Finset I, K.card ≤ 2 ∧
          ∀ j ∈ X, Hit (B j) K ∨ Hit (B a) (G j) ∨ i ∈ G j := by
      obtain ⟨K, hk, good⟩ := raw a ha i hi
      refine ⟨(G a).erase i ∪ K, ?_, ?_⟩
      · have hc := Finset.card_union_le ((G a).erase i) K
        rw [Finset.card_erase_of_mem hi] at hc
        have hh := low a ha
        omega
      · intro j hj
        rcases good j hj with h | h | h
        · exact Or.inl (hit_mono Finset.subset_union_left h)
        · exact Or.inl (hit_mono Finset.subset_union_right h)
        · exact Or.inr h
    have bound := guard_class_packing X B G d 2 2 (3*d) load apart low
      (fun H => fiber_bound X B d E H cap base sub pos load) cut
    omega
  · push_neg at low
    obtain ⟨a, ha, hbig⟩ := low
    have ne (j : J) (hj : j ∈ X) : 0 < (B j).card := by
      apply Finset.card_pos.mpr
      apply Finset.nonempty_iff_ne_empty.mpr
      intro e
      have h := pos j hj
      rw [e, base] at h
      cases h
    have single (j : J) (hj : j ∈ X) (h : 2 < (G j).card) : ∃ t, B j = {t} := by
      apply Finset.card_eq_one.mp
      have hb : 2 * (B j).card + (G j).card ≤ 6 := endpoint j hj
      have hn := ne j hj
      omega
    let U := E.filter fun i => f {i} = true
    have hU : U.card ≤ 3 := by
      have hc := cap ∅ base ∅ U (by simp) (by
        intro i hi
        exact ⟨by simp, by simpa using (Finset.mem_filter.mp hi).2⟩)
      simpa using hc
    have big_hit (j : J) (hj : j ∈ X) (h : 2 < (G j).card) : Hit (B j) U := by
      obtain ⟨t, ht⟩ := single j hj h
      have hm : t ∈ B j := by simp [ht]
      exact ⟨t, hm, Finset.mem_filter.mpr ⟨sub j hj hm, by simpa only [ht] using pos j hj⟩⟩
    let Y := X.filter fun j => ¬ Hit (B j) (G a) ∧ (G j).card ≤ 2
    have ysub : Y ⊆ X := Finset.filter_subset _ _
    have avoid (j : J) (hj : j ∈ Y) : ¬ Hit (B j) (G a) := (Finset.mem_filter.mp hj).2.1
    have small (j : J) (hj : j ∈ Y) : (G j).card ≤ 2 := (Finset.mem_filter.mp hj).2.2
    have noCross (j : J) (hj : j ∈ Y) : ¬ Hit (B a) (G j) := by
      rintro ⟨t, hta, htGj⟩
      obtain ⟨p, hp⟩ := single a ha hbig
      have htp : t = p := Finset.mem_singleton.mp (by simpa only [hp] using hta)
      have h1 : B a ⊆ insert t (B j) := by
        rw [hp, ← htp]
        exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
      have hz : f (insert t (B j)) = false := (Finset.mem_filter.mp htGj).2
      have ht := positive_face cap (pos a ha) h1
        (Finset.insert_subset (sub a ha hta) (sub j (ysub hj))) (by
          apply Finset.disjoint_left.mpr
          intro z hz' hzg
          rcases Finset.mem_insert.mp hz' with e | h
          · subst z
            exact Finset.disjoint_left.mp (apart a ha) hta hzg
          · exact avoid j hj ⟨z, h, hzg⟩)
      rw [ht] at hz
      cases hz
    have miss (i : I) (hi : i ∈ G a) :
        (Y.filter fun j => i ∉ G j).card ≤ d := by
      obtain ⟨K, hk, good⟩ := raw a ha i hi
      have cover : (Y.filter fun j => i ∉ G j) ⊆ X.filter fun j => Hit (B j) K := by
        intro j hj
        obtain ⟨hy, hn⟩ := Finset.mem_filter.mp hj
        refine Finset.mem_filter.mpr ⟨ysub hy, ?_⟩
        rcases good j (ysub hy) with h | h | h | h
        · exact (avoid j hy (hit_mono (Finset.erase_subset _ _) h)).elim
        · exact h
        · exact (noCross j hy h).elim
        · exact (hn h).elim
      exact ((Finset.card_le_card cover).trans (count_hits X B d load K)).trans
        (by simpa using Nat.mul_le_mul_right d hk)
    have misses : Y.card * ((G a).card - 2) ≤ (G a).card * d := by
      calc
        _ = ∑ _j ∈ Y, ((G a).card - 2) := by simp [nsmul_eq_mul]
        _ ≤ ∑ j ∈ Y, ((G a).filter fun i => i ∉ G j).card := by
          apply Finset.sum_le_sum
          intro j hj
          have hs : G a ⊆ ((G a).filter fun i => i ∉ G j) ∪ G j := by
            intro i hi
            by_cases h : i ∈ G j
            · exact Finset.mem_union_right _ h
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩)
          have hu := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
          have hj2 := small j hj
          omega
        _ = ∑ i ∈ G a, (Y.filter fun j => i ∉ G j).card := by
          simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [Finset.sum_comm]
        _ ≤ ∑ _i ∈ G a, d := Finset.sum_le_sum miss
        _ = _ := by simp [nsmul_eq_mul]
    have cover : X ⊆ (X.filter fun j => Hit (B j) U) ∪
        (X.filter fun j => Hit (B j) (G a)) ∪ Y := by
      intro j hj
      by_cases hg : Hit (B j) (G a)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, hg⟩))
      by_cases hs : (G j).card ≤ 2
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, hg, hs⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hj, big_hit j hj (by omega)⟩))
    have total : X.card ≤ 3 * d + (G a).card * d + Y.card := by
      have h := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
      have h' := Finset.card_union_le (X.filter fun j => Hit (B j) U)
        (X.filter fun j => Hit (B j) (G a))
      have h₁ := (count_hits X B d load U).trans (Nat.mul_le_mul_right d hU)
      have h₂ := count_hits X B d load (G a)
      omega
    have hb : 2 * (B a).card + (G a).card ≤ 6 := endpoint a ha
    have hn := ne a ha
    have splitCard : (G a).card = 3 ∨ (G a).card = 4 := by omega
    rcases splitCard with e | e <;> rw [e] at misses total <;> omega

end GuardPeel



end Problem
