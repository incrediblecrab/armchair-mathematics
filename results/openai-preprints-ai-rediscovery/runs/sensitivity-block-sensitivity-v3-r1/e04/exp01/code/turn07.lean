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

namespace TriplePins

abbrev I := Fin 33
def grp (i : I) := i.val / 3
def mates (i : I) : Finset I := Finset.univ.filter fun j => grp j = grp i ∧ j ≠ i
def outside (i : I) : Finset I := Finset.univ.filter fun j => grp j ≠ grp i
def third (i j : I) : Finset I := Finset.univ.filter fun k => grp k ≠ grp i ∧ grp k ≠ grp j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem sizes : (∀ i, (mates i).card = 2 ∧ (outside i).card = 30) ∧
    (∀ i j, grp i ≠ grp j → (third i j).card = 27) := by decide

def mask (S : Finset I) : I → Bool := fun i => decide (i ∈ S)
def toggle (S : Finset I) (i : I) := if i ∈ S then S.erase i else insert i S
def err (f : (I → Bool) → Bool) (c : Bool) (S : Finset I) : ℕ :=
  if f (mask S) = c then 0 else 1

theorem flip_mask (S : Finset I) (i : I) : flip (mask S) {i} = mask (toggle S i) := by
  classical
  funext j
  by_cases hi : i ∈ S <;> by_cases hj : j = i <;> simp_all [flip, mask, toggle]

section
variable (f : (I → Bool) → Bool) (hs : sensitivity f ≤ 4)
include hs

theorem cap (S D : Finset I) (c : Bool) (h : f (mask S) = c) :
    (∑ i ∈ D, err f c (toggle S i)) ≤ 4 := by
  classical
  have he : (∑ i ∈ D, err f c (toggle S i)) =
      (D.filter fun i => f (flip (mask S) {i}) ≠ f (mask S)).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : f (mask (toggle S i)) = c <;> simp [flip_mask, h, err, hi]
  rw [he]
  have hsup {J : Type} [Fintype J] (g : (J → Bool) → Bool) (x : J → Bool) :
      sensitivityAt g x ≤ sensitivity g := by
    unfold sensitivity
    exact Finset.le_sup (f := sensitivityAt g) (Finset.mem_univ x)
  refine le_trans (b := sensitivityAt f (mask S)) (Finset.card_le_card ?_) ((hsup f _).trans hs)
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩

theorem propagate (S D : Finset I) (c : Bool) :
    (∑ i ∈ D, err f c (toggle S i)) ≤ 4 + D.card * err f c S := by
  by_cases h : f (mask S) = c
  · simpa [err, h] using cap f hs S D c h
  · have H : (∑ i ∈ D, err f c (toggle S i)) ≤ ∑ _i ∈ D, 1 := by
      exact Finset.sum_le_sum fun i _ => by simp [err]; split <;> omega
    simpa [err, h] using H.trans (Nat.le_add_left _ 4)

theorem pinned (S D G : Finset I) (c : Bool) (h : f (mask S) = c)
    (hd : Disjoint D G) (hg : G.card = 2)
    (hh : ∀ i ∈ G, f (mask (toggle S i)) ≠ c) :
    (∑ i ∈ D, err f c (toggle S i)) ≤ 2 := by
  have H := cap f hs S (D ∪ G) c h
  rw [Finset.sum_union hd] at H
  have hG : (∑ i ∈ G, err f c (toggle S i)) = 2 := by
    calc
      _ = ∑ _i ∈ G, 1 := Finset.sum_congr rfl fun i hi => by simp [err, hh i hi]
      _ = 2 := by simp [hg]
  omega

theorem six (S D : Finset I) (hd : D.card = 6) :
    2 ≤ 2 * err f false S + ∑ i ∈ D, err f true (toggle S i) := by
  by_cases h : f (mask S) = false
  · have H := cap f hs S D false h
    have H' : (∑ i ∈ D, err f false (toggle S i)) +
        (∑ i ∈ D, err f true (toggle S i)) = 6 := by
      rw [← Finset.sum_add_distrib]
      calc
        _ = ∑ _i ∈ D, 1 := Finset.sum_congr rfl fun i _ => by
          cases hv : f (mask (toggle S i)) <;> simp [err, hv]
        _ = 6 := by simp [hd]
    omega
  · simp [err, h]

theorem grow (i : I) (S : Finset I) (c : Bool)
    (hS : ∀ j ∈ outside i, j ∉ S)
    (hfirst : (∑ j ∈ outside i, err f c (toggle S j)) ≤ 2) :
    (∑ j ∈ outside i, ∑ k ∈ third i j, err f c (insert k (insert j S))) ≤ 174 := by
  have first : (∑ j ∈ outside i, err f c (insert j S)) ≤ 2 := by
    convert hfirst using 1
    exact Finset.sum_congr rfl fun j hj => by rw [toggle, if_neg (hS j hj)]
  calc
    _ ≤ ∑ j ∈ outside i, (4 + 27 * err f c (insert j S)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      have H := propagate f hs (insert j S) (third i j) c
      rw [sizes.2 i j (Ne.symm hj')] at H
      refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) H
      intro k hk
      obtain ⟨hki, hkj⟩ := (Finset.mem_filter.mp hk).2
      have hout : k ∈ outside i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩
      have hne : k ≠ j := fun eq => hkj (congrArg grp eq)
      simp [toggle, hne, hS k hout]
    _ ≤ 174 := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
        (sizes.1 i).2]
      omega

end

def tot (F : I → I → I → ℕ) : ℕ :=
  ∑ i, ∑ j ∈ outside i, ∑ k ∈ third i j, F i j k

def wt (F : I → I → I → ℕ) (i j k : I) : ℕ :=
  if grp j ≠ grp i ∧ grp k ≠ grp i ∧ grp k ≠ grp j then F i j k else 0

theorem tot_full (F : I → I → I → ℕ) :
    tot F = ∑ i, ∑ j, ∑ k, wt F i j k := by
  unfold tot
  apply Finset.sum_congr rfl
  intro i _
  rw [outside, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : grp j = grp i
  · simp [wt, h]
  · have hh : grp j ≠ grp i := h
    rw [if_pos hh, third, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    unfold wt
    by_cases hk : grp k ≠ grp i ∧ grp k ≠ grp j
    · rw [if_pos hk, if_pos (show grp j ≠ grp i ∧ grp k ≠ grp i ∧ grp k ≠ grp j from ⟨hh,hk⟩)]
    · rw [if_neg hk, if_neg (show ¬(grp j ≠ grp i ∧ grp k ≠ grp i ∧ grp k ≠ grp j) from
        fun H => hk H.2)]

theorem tot_rot (F : I → I → I → ℕ) :
    tot (fun i j k => F j k i) = tot F := by
  have shift (i j k : I) : wt (fun a b c => F b c a) i j k = wt F j k i := by
    have H : (grp j ≠ grp i ∧ grp k ≠ grp i ∧ grp k ≠ grp j) ↔
        (grp k ≠ grp j ∧ grp i ≠ grp j ∧ grp i ≠ grp k) := by grind
    simp only [wt, H]
  simp only [tot_full, shift]
  calc
    _ = ∑ j : I, ∑ i : I, ∑ k : I, wt F j k i := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem tot_const (a : ℕ) : tot (fun _ _ _ => a) = 26730 * a := by
  unfold tot
  calc
    _ = ∑ i : I, ∑ _j ∈ outside i, 27 * a := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j hj
      have h := (Finset.mem_filter.mp hj).2
      simp [sizes.2 i j (Ne.symm h)]
    _ = _ := by
      have h30 (i : I) := (sizes.1 i).2
      simp [h30]
      omega

theorem tot_add (F G : I → I → I → ℕ) :
    tot (fun i j k => F i j k + G i j k) = tot F + tot G := by
  simp [tot, Finset.sum_add_distrib]

theorem tot_scale (a : ℕ) (F : I → I → I → ℕ) :
    tot (fun i j k => a * F i j k) = a * tot F := by
  simp [tot, Finset.mul_sum]

theorem tot_le {F G : I → I → I → ℕ}
    (h : ∀ i j k, grp j ≠ grp i → grp k ≠ grp i → grp k ≠ grp j → F i j k ≤ G i j k) :
    tot F ≤ tot G := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j hj
  apply Finset.sum_le_sum
  intro k hk
  exact h i j k (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2.1
    (Finset.mem_filter.mp hk).2.2

def tri (i j k : I) : Finset I := insert k (insert j {i})
def dirs (i j k : I) := (mates i ∪ mates j) ∪ mates k
def marked (h : Finset I → ℕ) (i j k : I) :=
  ∑ l ∈ mates i, h (insert k (insert j {i,l}))

theorem tri_rot (i j k : I) : tri i j k = tri j k i := by
  ext t
  simp only [tri, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem dirs_split (h : Finset I → ℕ) (i j k : I)
    (hji : grp j ≠ grp i) (hki : grp k ≠ grp i) (hkj : grp k ≠ grp j) :
    (dirs i j k).card = 6 ∧
    (∑ l ∈ dirs i j k, h (toggle (tri i j k) l)) =
      (marked h i j k + marked h j k i) + marked h k i j := by
  have d {a b : I} (hab : grp b ≠ grp a) : Disjoint (mates a) (mates b) := by
    apply Finset.disjoint_left.mpr
    intro l ha hb
    exact hab ((Finset.mem_filter.mp hb).2.1.symm.trans (Finset.mem_filter.mp ha).2.1)
  have dij := d hji
  have dijk : Disjoint (mates i ∪ mates j) (mates k) := by
    apply Finset.disjoint_left.mpr
    intro l hl hk
    rcases Finset.mem_union.mp hl with hi | hj
    · exact Finset.disjoint_left.mp (d hki) hi hk
    · exact Finset.disjoint_left.mp (d hkj) hj hk
  have one (a b c : I) (hb : grp b ≠ grp a) (hc : grp c ≠ grp a) :
      (∑ l ∈ mates a, h (toggle (tri a b c) l)) = marked h a b c := by
    apply Finset.sum_congr rfl
    intro l hl
    obtain ⟨hga,hla⟩ := (Finset.mem_filter.mp hl).2
    have hlb : l ≠ b := fun e => hb ((congrArg grp e).symm.trans hga)
    have hlc : l ≠ c := fun e => hc ((congrArg grp e).symm.trans hga)
    congr 1
    have hn : l ∉ tri a b c := by simp [tri, hlc, hlb, hla]
    rw [toggle, if_neg hn]
    ext t
    simp only [tri, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have two : (∑ l ∈ mates j, h (toggle (tri i j k) l)) = marked h j k i := by
    rw [tri_rot i j k]
    exact one j k i hkj hji.symm
  have three : (∑ l ∈ mates k, h (toggle (tri i j k) l)) = marked h k i j := by
    rw [tri_rot i j k, tri_rot j k i]
    exact one k i j hki.symm hkj.symm
  constructor
  · rw [dirs, Finset.card_union_of_disjoint dijk, Finset.card_union_of_disjoint dij,
        (sizes.1 i).1, (sizes.1 j).1, (sizes.1 k).1]
  · rw [dirs, Finset.sum_union dijk, Finset.sum_union dij, one i j k hji hki, two, three]

theorem aggregate (g h : Finset I → ℕ)
    (single : ∀ i : I, (∑ j ∈ outside i, ∑ k ∈ third i j, g (tri i j k)) ≤ 174)
    (pair : ∀ i : I, ∀ l ∈ mates i,
      (∑ j ∈ outside i, ∑ k ∈ third i j, h (insert k (insert j {i,l}))) ≤ 174)
    (cut : ∀ i j k : I, (dirs i j k).card = 6 →
      2 ≤ 2 * g (tri i j k) + ∑ l ∈ dirs i j k, h (toggle (tri i j k) l)) :
    False := by
  let G := fun i j k => g (tri i j k)
  let H := marked h
  have sg : tot G ≤ 5742 := by
    calc
      _ ≤ ∑ _i : I, 174 := Finset.sum_le_sum fun i _ => single i
      _ = _ := by simp
  have sh : tot H ≤ 11484 := by
    unfold tot
    calc
      _ = ∑ i : I, ∑ l ∈ mates i, ∑ j ∈ outside i, ∑ k ∈ third i j,
          h (insert k (insert j {i,l})) := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          _ = ∑ j ∈ outside i, ∑ l ∈ mates i, ∑ k ∈ third i j,
              h (insert k (insert j {i,l})) :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ ≤ ∑ i : I, ∑ _l ∈ mates i, 174 := by
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l hl => pair i l hl
      _ = _ := by
        have h2 (i : I) := (sizes.1 i).1
        simp [h2]
  have C : tot (fun _ _ _ => 2) ≤ tot (fun i j k =>
      2 * G i j k + ((H i j k + H j k i) + H k i j)) := by
    apply tot_le
    intro i j k hji hki hkj
    obtain ⟨hc,he⟩ := dirs_split h i j k hji hki hkj
    have T := cut i j k hc
    rw [he] at T
    exact T
  have rot2 : tot (fun i j k => H k i j) = tot H :=
    (tot_rot (fun i j k => H j k i)).trans (tot_rot H)
  rw [tot_const, tot_add, tot_scale, tot_add, tot_add, tot_rot H, rot2] at C
  omega

theorem swap (a b : I) : ({a,b} : Finset I) = {b,a} := by
  ext t
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact or_comm

theorem del {a b : I} (hab : a ≠ b) : toggle {a,b} a = {b} := by
  rw [toggle, if_pos (Finset.mem_insert_self _ _)]
  ext t
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  grind

set_option maxRecDepth 8192 in
theorem no_completion (f : (I → Bool) → Bool)
    (single : ∀ i : I, f (mask {i}) = false)
    (pair : ∀ i l : I, l ∈ mates i → f (mask {i,l}) = true) :
    ¬ sensitivity f ≤ 4 := by
  intro hs
  apply aggregate (err f false) (err f true)
  · intro i
    refine grow f hs i {i} false ?_ ?_
    · intro j hj h
      exact (Finset.mem_filter.mp hj).2 (congrArg grp (Finset.mem_singleton.mp h))
    · refine pinned f hs {i} (outside i) (mates i) false (single i) ?_ (sizes.1 i).1 ?_
      · apply Finset.disjoint_left.mpr
        intro l ho hm
        exact (Finset.mem_filter.mp ho).2 (Finset.mem_filter.mp hm).2.1
      · intro l hl
        have hn : l ∉ ({i} : Finset I) := fun h =>
          (Finset.mem_filter.mp hl).2.2 (Finset.mem_singleton.mp h)
        have he : toggle {i} l = {i,l} := by
          rw [toggle, if_neg hn]
          exact swap l i
        rw [he, pair i l hl] <;> decide
  · intro i l hl
    have hm := (Finset.mem_filter.mp hl).2
    have hd : Disjoint (outside i) ({i,l} : Finset I) := by
      apply Finset.disjoint_left.mpr
      intro j hj hp
      have hn := (Finset.mem_filter.mp hj).2
      rcases Finset.mem_insert.mp hp with hi | h
      · exact hn (congrArg grp hi)
      · exact hn ((congrArg grp (Finset.mem_singleton.mp h)).trans hm.1)
    refine grow f hs i {i,l} true (fun j hj => Finset.disjoint_left.mp hd hj) ?_
    refine pinned f hs {i,l} (outside i) {i,l} true (pair i l hl) hd ?_ ?_
    · simp [Ne.symm hm.2]
    · intro j hj
      rcases Finset.mem_insert.mp hj with hi | h
      · subst j
        rw [del (Ne.symm hm.2), single] <;> decide
      · have he := Finset.mem_singleton.mp h
        subst j
        rw [swap i l, del hm.2, single] <;> decide
  · intro i j k hd
    exact six f hs (tri i j k) (dirs i j k) hd

end TriplePins



end Problem
