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

open scoped BigOperators

private theorem thin_nonnegative_columns {A K : Type} [Fintype A] [Fintype K]
    (v : A → K → ℝ) (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∃ u : A → ℝ, (∀ a, 0 ≤ u a) ∧
      (∀ k, ∑ a, u a * v a k = ∑ a, w a * v a k) ∧
      (Finset.univ.filter fun a => 0 < u a).card ≤ Fintype.card K := by
  classical
  let Good (u : A → ℝ) :=
    (∀ a, 0 ≤ u a) ∧ ∀ k, ∑ a, u a * v a k = ∑ a, w a * v a k
  let Pn (n : ℕ) := ∃ u : A → ℝ, Good u ∧
    (Finset.univ.filter fun a => 0 < u a).card = n
  have hex : ∃ n, Pn n := ⟨_, w, ⟨hw, fun _ => rfl⟩, rfl⟩
  obtain ⟨u, hgood, hnum⟩ := Nat.find_spec hex
  obtain ⟨hu, he⟩ := hgood
  refine ⟨u, hu, he, ?_⟩
  let S := Finset.univ.filter fun a => 0 < u a
  change S.card ≤ Fintype.card K
  by_contra! hlarge
  let col : S → K → ℝ := fun a => v a.val
  have hdep : ¬ LinearIndependent ℝ col := by
    intro h
    have hle := h.fintype_card_le_finrank
    have : S.card ≤ Fintype.card K := by simpa using hle
    omega
  rw [Fintype.linearIndependent_iff] at hdep
  push_neg at hdep
  obtain ⟨c, hc, b, hb⟩ := hdep
  have hdir : ∃ d : S → ℝ, ∑ a, d a • col a = 0 ∧ ∃ j, 0 < d j := by
    by_cases h : 0 < c b
    · exact ⟨c, hc, b, h⟩
    · refine ⟨fun a => -c a, ?_, b, by rcases lt_or_gt_of_ne hb with h' | h' <;> linarith⟩
      simp only [neg_smul, Finset.sum_neg_distrib, hc, neg_zero]
  obtain ⟨d, hd, j, hj⟩ := hdir
  let D (a : A) := if h : a ∈ S then d ⟨a, h⟩ else 0
  have hzero (k : K) : ∑ a, D a * v a k = 0 := by
    calc
      _ = ∑ a ∈ S, D a * v a k := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro a _ ha
        simp [D, ha]
      _ = ∑ a : S, d a * v a.val k := by
        rw [← Finset.sum_attach S (fun a => D a * v a k)]
        exact Finset.sum_congr rfl fun a _ => by simp [D, a.property]
      _ = 0 := by
        simpa [Finset.sum_apply, col] using congrFun hd k
  let H := Finset.univ.filter fun a => 0 < D a
  have hH : H.Nonempty := ⟨j.val, by simpa [H, D, j.property] using hj⟩
  obtain ⟨b, hbH, hbmin⟩ := H.exists_min_image (fun a => u a / D a) hH
  have hbD : 0 < D b := (Finset.mem_filter.mp hbH).2
  let t := u b / D b
  have ht : 0 ≤ t := div_nonneg (hu _) hbD.le
  let z (a : A) := u a - t * D a
  have hz (a : A) : 0 ≤ z a := by
    apply sub_nonneg.mpr
    by_cases ha : 0 < D a
    · exact (le_div_iff₀ ha).mp (hbmin a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt ha)).trans (hu a)
  have hzsum (k : K) : ∑ a, z a * v a k = ∑ a, w a * v a k := by
    simp only [z, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hzero, mul_zero, sub_zero, he]
  let T := Finset.univ.filter fun a => 0 < z a
  have hsub : T ⊆ S := by
    intro a ha
    by_contra h
    have hp := (Finset.mem_filter.mp ha).2
    have hn : ¬0 < u a := by simpa [S] using h
    simpa [z, D, h, hn] using hp
  have hbS : b ∈ S := by
    by_contra h
    simp [D, h] at hbD
  have hbT : b ∉ T := by simp [T, z, t, div_mul_cancel₀ _ hbD.ne']
  have hlt : T < S := lt_of_le_of_ne hsub (fun e => hbT (e ▸ hbS))
  have hsmall : Pn T.card := ⟨z, ⟨hz, hzsum⟩, rfl⟩
  have hmin := Nat.find_min' hex hsmall
  have hlt' := Finset.card_lt_card hlt
  change S.card = Nat.find hex at hnum
  omega

theorem fractional_packing_sparse {I J : Type} [Fintype I] [Fintype J]
    (B : J → Finset I) (k : ℕ) (hB : ∀ j, (B j).card ≤ k)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hcap : ∀ i, (∑ j, if i ∈ B j then w j else 0) ≤ 1) :
    ∃ u : J → ℝ, (∀ j, 0 ≤ u j) ∧
      (∀ i, (∑ j, if i ∈ B j then u j else 0) ≤ 1) ∧
      (∑ j, u j) = ∑ j, w j ∧
      ((Finset.univ.filter fun j => 0 < u j).card : ℝ) ≤
        (k : ℝ) * (∑ j, w j) + 1 := by
  classical
  let load (u : J → ℝ) (i : I) := ∑ j, if i ∈ B j then u j else 0
  let col : J ⊕ I → Option I → ℝ
    | .inl _, none => 1
    | .inl j, some i => if i ∈ B j then 1 else 0
    | .inr _, none => 0
    | .inr a, some i => if a = i then 1 else 0
  let p : J ⊕ I → ℝ := Sum.elim w (fun i => 1 - load w i)
  have hp (a) : 0 ≤ p a := by
    cases a with
    | inl j => exact hw j
    | inr i => exact sub_nonneg.mpr (hcap i)
  obtain ⟨z, hz, he, hn⟩ := thin_nonnegative_columns col p hp
  let u (j : J) := z (.inl j)
  let v (i : I) := z (.inr i)
  have hmass : ∑ j, u j = ∑ j, w j := by
    simpa [u, col, p, Fintype.sum_sum_type] using he none
  have hfill (i : I) : load u i + v i = 1 := by
    have h := he (some i)
    simpa [load, col, p, u, v, Fintype.sum_sum_type, mul_ite] using h
  have hcnt {X : Type} [Fintype X] (q : X → Prop) [DecidablePred q] :
      (Finset.univ.filter q).card = ∑ x : X, if q x then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp
  let S := Finset.univ.filter fun j => 0 < u j
  let F := Finset.univ.filter fun i => 0 < v i
  let T := Finset.univ.filter fun i => ¬0 < v i
  have hsize : S.card + F.card ≤ Fintype.card I + 1 := by
    simpa only [S, F, hcnt, Fintype.sum_sum_type, u, v, Fintype.card_option] using hn
  have hpart : F.card + T.card = Fintype.card I := by
    simp only [F, T, hcnt, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : I, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : 0 < v i <;> simp [h]
      _ = _ := by simp
  have hst : S.card ≤ T.card + 1 := by omega
  have htight (i : I) (hi : i ∈ T) : load u i = 1 := by
    have h := (Finset.mem_filter.mp hi).2
    have hv : 0 ≤ v i := hz (.inr i)
    have := hfill i
    linarith
  have hT : (T.card : ℝ) ≤ ∑ i, load u i := by
    calc
      _ = ∑ _i ∈ T, (1 : ℝ) := by simp
      _ = ∑ i ∈ T, load u i := Finset.sum_congr rfl fun i hi => (htight i hi).symm
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro i _ _
        exact Finset.sum_nonneg fun j _ => by
          by_cases h : i ∈ B j <;> simp [h, u, hz]
  have hload : ∑ i, load u i ≤ (k : ℝ) * ∑ j, w j := by
    calc
      _ = ∑ j, ∑ i, if i ∈ B j then u j else 0 := Finset.sum_comm
      _ = ∑ j, ((B j).card : ℝ) * u j := by
        apply Finset.sum_congr rfl
        intro j _
        simp [← Finset.sum_filter, nsmul_eq_mul]
      _ ≤ ∑ j, (k : ℝ) * u j := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB j) (hz (.inl j))
      _ = _ := by rw [← Finset.mul_sum, hmass]
  refine ⟨u, fun j => hz (.inl j), fun i => ?_, hmass, ?_⟩
  · change load u i ≤ 1
    have := hfill i
    have hv : 0 ≤ v i := hz (.inr i)
    linarith
  · change (S.card : ℝ) ≤ _
    have hs : (S.card : ℝ) ≤ (T.card : ℝ) + 1 := by exact_mod_cast hst
    linarith

noncomputable def cutBitLoad {I : Type} [Fintype I] (u : Bool → ℝ)
    (f : (I → Bool) → Bool) (x : I → Bool) : ℝ :=
  ∑ i, if f (flip x {i}) ≠ f x then u (x i) else 0

private theorem cut_shrink {I : Type} [Fintype I] (u : Bool → ℝ)
    (hu : ∀ b, 0 < u b) (f : (I → Bool) → Bool) (L : ℝ)
    (hL : ∀ x, cutBitLoad u f x ≤ L * u (f x))
    (B : Finset I) (hB : f (flip (fun _ => false) B) = true) :
    ∃ A ⊆ B, f (flip (fun _ => false) A) = true ∧ (A.card : ℝ) ≤ L := by
  classical
  let z : I → Bool := fun _ => false
  let G := B.powerset.filter fun A => f (flip z A) = true
  have hmem : B ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl), hB⟩
  obtain ⟨A, hA, hmin⟩ := G.exists_min_image Finset.card ⟨B, hmem⟩
  have hAB : A ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  have htrue : f (flip z A) = true := (Finset.mem_filter.mp hA).2
  refine ⟨A, hAB, htrue, ?_⟩
  have hedge (i : I) (hi : i ∈ A) : f (flip (flip z A) {i}) ≠ f (flip z A) := by
    have hflip : flip (flip z A) {i} = flip z (A.erase i) := by
      funext a
      by_cases h : a = i
      · subst a
        simp [flip, z, hi]
      · simp [flip, z, h]
    rw [hflip, htrue]
    intro he
    have hm : A.erase i ∈ G := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hAB), he⟩
    have hge := hmin _ hm
    have heq := Finset.card_erase_of_mem hi
    have hpos := Finset.card_pos.mpr (show A.Nonempty from ⟨i, hi⟩)
    omega
  let V (i : I) := if f (flip (flip z A) {i}) ≠ f (flip z A) then u (flip z A i) else 0
  have hleft : (A.card : ℝ) * u true ≤ cutBitLoad u f (flip z A) := by
    calc
      _ = ∑ _i ∈ A, u true := by simp
      _ = ∑ i ∈ A, V i := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [V, if_pos (hedge i hi)]
        simp [flip, z, hi]
      _ ≤ ∑ i, V i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro i _ _
        dsimp only [V]
        split
        · exact (hu _).le
        · exact le_rfl
  have hright := hL (flip z A)
  rw [htrue] at hright
  exact le_of_not_gt fun h =>
    (not_lt_of_ge (hleft.trans hright)) (mul_lt_mul_of_pos_right h (hu true))

private noncomputable def cutExtendOn {I : Type} (S : Finset I)
    (y : S → Bool) (i : I) : Bool :=
  if h : i ∈ S then y ⟨i, h⟩ else false

private theorem cut_restrict_load {I : Type} [Fintype I] (S : Finset I)
    (u : Bool → ℝ) (hu : ∀ b, 0 < u b) (f : (I → Bool) → Bool) (y : S → Bool) :
    cutBitLoad u (fun a => f (cutExtendOn S a)) y ≤ cutBitLoad u f (cutExtendOn S y) := by
  classical
  have hsingle (a : S) : cutExtendOn S (flip y {a}) = flip (cutExtendOn S y) {a.val} := by
    funext j
    by_cases hj : j ∈ S
    · by_cases he : j = a.val
      · subst j
        simp [cutExtendOn, flip, a.property]
      · have hh : (⟨j, hj⟩ : S) ≠ a := fun e => he (congrArg Subtype.val e)
        simp [cutExtendOn, flip, hj, he, hh]
    · have hne : j ≠ a.val := by
        rintro rfl
        exact hj a.property
      simp [cutExtendOn, flip, hj, hne]
  let V (i : I) := if f (flip (cutExtendOn S y) {i}) ≠ f (cutExtendOn S y)
    then u (cutExtendOn S y i) else 0
  calc
    _ = ∑ i : S, V i.val := by
      unfold cutBitLoad
      apply Finset.sum_congr rfl
      intro i _
      have h : cutExtendOn S y i.val = y i := by simp [cutExtendOn, i.property]
      simp only [hsingle, V, h]
    _ = ∑ i ∈ S, V i := Finset.sum_attach S V
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro i _ _
      change 0 ≤ V i
      dsimp only [V]
      split
      · exact (hu _).le
      · exact le_rfl

/-- A strict weighted fractional violation survives restriction to `N * k`
coordinates, where `k` bounds minimal accepting block size and `N > k * R`.
In particular `R = L²`, `L ≤ k` permits `N = k³ + 1`. -/
theorem weighted_packing_dimension_cutoff {I J : Type} [Fintype I] [Fintype J]
    (k N : ℕ) (hk : 0 < k) (L R : ℝ) (hLk : L < (k : ℝ) + 1)
    (hR : 0 ≤ R) (hN : (k : ℝ) * R < N)
    (c : Bool → ℝ) (hc : ∀ b, 0 < c b) (f : (I → Bool) → Bool)
    (hf : f (fun _ => false) = false)
    (hL : ∀ x, cutBitLoad c f x ≤ L * c (f x))
    (A : J → Finset I) (hA : ∀ j, f (flip (fun _ => false) (A j)) = true)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hcap : ∀ i, (∑ j, if i ∈ A j then w j else 0) ≤ 1)
    (hmass : R < ∑ j, w j) :
    ∃ (S : Finset I) (g : (S → Bool) → Bool) (B : J → Finset S) (v : J → ℝ),
      S.card ≤ N * k ∧ g (fun _ => false) = false ∧
      (∀ y, cutBitLoad c g y ≤ L * c (g y)) ∧
      (∀ j, 0 ≤ v j) ∧ (∀ i, (∑ j, if i ∈ B j then v j else 0) ≤ 1) ∧
      R < ∑ j, v j ∧ (Finset.univ.filter fun j => 0 < v j).card ≤ N ∧
      ∀ j, 0 < v j → g (flip (fun _ => false) (B j)) = true := by
  classical
  choose D hDA hDt hDr using fun j => cut_shrink c hc f L hL (A j) (hA j)
  have hrank (j : J) : (D j).card ≤ k := by
    by_contra! h
    have hh : k + 1 ≤ (D j).card := h
    have hh' : (k : ℝ) + 1 ≤ ((D j).card : ℝ) := by exact_mod_cast hh
    linarith [hDr j]
  have hDcap (i : I) : (∑ j, if i ∈ D j then w j else 0) ≤ 1 := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hcap i)
    by_cases h : i ∈ D j
    · simp [h, hDA j h]
    · by_cases ha : i ∈ A j <;> simp [h, ha, hw]
  let W := ∑ j, w j
  have hWp : 0 < W := lt_of_le_of_lt hR hmass
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk
  have hroom : R < min W ((N : ℝ) / k) := lt_min hmass
    ((lt_div_iff₀ hkp).mpr (by simpa [mul_comm] using hN))
  obtain ⟨V, hRV, hVm⟩ := exists_between hroom
  have hVW : V < W := hVm.trans_le (min_le_left _ _)
  have hVk : V * k < N := (lt_div_iff₀ hkp).mp (hVm.trans_le (min_le_right _ _))
  let t := V / W
  have ht : 0 ≤ t := div_nonneg (hR.trans hRV.le) hWp.le
  have ht1 : t ≤ 1 := (div_le_one hWp).mpr hVW.le
  have hscaled (i : I) : (∑ j, if i ∈ D j then t * w j else 0) ≤ 1 := by
    calc
      _ = t * ∑ j, if i ∈ D j then w j else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : i ∈ D j <;> simp [h]
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left (hDcap i) ht
      _ ≤ 1 := by simpa using ht1
  obtain ⟨v, hv, hvc, hvs, hsz⟩ :=
    fractional_packing_sparse D k hrank (fun j => t * w j)
      (fun j => mul_nonneg ht (hw j)) hscaled
  have hsum : ∑ j, t * w j = V := by
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ hWp.ne'
  rw [hsum] at hvs hsz
  let F := Finset.univ.filter fun j => 0 < v j
  have hF : F.card ≤ N := by
    have hlt : (F.card : ℝ) < (N : ℝ) + 1 := by
      change ((Finset.univ.filter fun j => 0 < v j).card : ℝ) < _
      linarith only [hsz, hVk, mul_comm V (k : ℝ)]
    have hh : F.card < N + 1 := by exact_mod_cast hlt
    omega
  let S := F.biUnion D
  have hS : S.card ≤ N * k := by
    calc
      _ ≤ ∑ j ∈ F, (D j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ F, k := Finset.sum_le_sum fun j _ => hrank j
      _ = F.card * k := by simp
      _ ≤ N * k := Nat.mul_le_mul_right _ hF
  let B (j : J) := Finset.univ.filter fun i : S => i.val ∈ D j
  let g (y : S → Bool) := f (cutExtendOn S y)
  have hz : cutExtendOn S (fun _ => false) = fun _ => false := by
    funext i
    by_cases h : i ∈ S <;> simp [cutExtendOn, h]
  refine ⟨S, g, B, v, hS, ?_, ?_, hv, ?_, by rw [hvs]; exact hRV, hF, ?_⟩
  · simpa only [g, hz] using hf
  · intro y
    exact (cut_restrict_load S c hc f y).trans (hL _)
  · intro i
    simpa [B] using hvc i.val
  · intro j hj
    have hsub : D j ⊆ S := fun i hi =>
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hi⟩
    have he : cutExtendOn S (flip (fun _ => false) (B j)) =
        flip (fun _ => false) (D j) := by
      funext i
      by_cases hi : i ∈ S
      · simp [cutExtendOn, hi, flip, B]
      · have hd : i ∉ D j := fun h => hi (hsub h)
        simp [cutExtendOn, hi, flip, hd]
    simpa only [g, he] using hDt j



end Problem
