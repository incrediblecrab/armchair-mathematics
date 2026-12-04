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

noncomputable def ucTop {I : Type} [Fintype I] [DecidableEq I]
    (g : Finset I → Bool) (s : Finset I) : Finset I :=
  Finset.univ.filter fun i => g (insert i s) = true

theorem fractional_bound_of_isolated_descents
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (g : Finset I → Bool) (hzero : g ∅ = false)
    (hiso : ∀ (s : Finset I) i, i ∉ s → g s = true → g (insert i s) = false →
      (∀ j ∈ s, g ((insert i s).erase j) = false) ∧
      (∀ j, j ∉ insert i s → g (insert j (insert i s)) = false))
    (B : J → Finset I) (hB : ∀ b, g (B b) = true)
    (w : J → ℝ) (hw : ∀ b, 0 ≤ w b)
    (hload : ∀ i, (∑ b, if i ∈ B b then w b else 0) ≤ 1)
    (k h : ℝ) (hk₀ : 0 ≤ k) (hh₀ : 0 ≤ h)
    (hk : ∀ s, g s = false →
      ((Finset.univ.filter fun i => i ∉ s ∧ g (insert i s) = true).card : ℝ) ≤ k)
    (hh : ∀ b, (((ucTop g (B b))ᶜ).card : ℝ) ≤ h) :
    (∑ b, w b) ≤ k + h := by
  classical
  have memTop (i : I) (s : Finset I) :
      i ∈ ucTop g s ↔ g (insert i s) = true := by simp [ucTop]
  have step (s : Finset I) (i : I) (hs : g s = true) (hi' : g (insert i s) = true) :
      ucTop g (insert i s) = ucTop g s := by
    by_cases hi : i ∈ s
    · rw [Finset.insert_eq_of_mem hi]
    ext j
    simp only [memTop]
    by_cases hj : j ∈ s
    · have hji : j ∈ insert i s := Finset.mem_insert_of_mem hj
      rw [Finset.insert_eq_of_mem hji, Finset.insert_eq_of_mem hj, hs, hi']
    by_cases hji : j = i
    · subst j
      simp
    have hjout : j ∉ insert i s := by simp [hji, hj]
    have hiout : i ∉ insert j s := by simp [Ne.symm hji, hi]
    cases e : g (insert j s) with
    | false =>
      have hbad := (hiso s j hj hs e).2 i hiout
      rw [Finset.insert_comm] at hbad
      simp [hbad]
    | true =>
      have hgood : g (insert j (insert i s)) = true := by
        cases ee : g (insert j (insert i s)) with
        | true => rfl
        | false =>
          have hbad := (hiso (insert i s) j hjout hi' ee).1 i (Finset.mem_insert_self _ _)
          have herase : (insert j (insert i s)).erase i = insert j s := by
            ext t
            simp only [Finset.mem_erase, Finset.mem_insert]
            by_cases ht : t = i
            · subst t
              simp [Ne.symm hji, hi]
            · tauto
          rw [herase, e] at hbad
          contradiction
      simp [hgood]
  have interval (s u : Finset I) (hs : g s = true) (hsu : s ⊆ u)
      (hu : u ⊆ ucTop g s) : g u = true ∧ ucTop g u = ucTop g s := by
    have aux (D : Finset I) : D ⊆ ucTop g s →
        g (D ∪ s) = true ∧ ucTop g (D ∪ s) = ucTop g s := by
      induction D using Finset.induction_on with
      | empty => simp [hs]
      | @insert i D hi ih =>
        intro hD
        have hsub : D ⊆ ucTop g s := by
          intro t ht
          exact hD (Finset.mem_insert_of_mem ht)
        obtain ⟨hv, he⟩ := ih hsub
        have hit := hD (Finset.mem_insert_self i D)
        rw [← he] at hit
        have hnext := (memTop i (D ∪ s)).mp hit
        have eu : insert i D ∪ s = insert i (D ∪ s) := by
          ext t
          simp
        rw [eu]
        exact ⟨hnext, (step _ _ hv hnext).trans he⟩
    simpa only [Finset.union_eq_left.mpr hsu] using aux u hu
  let T (b : J) := ucTop g (B b)
  have incl (b : J) : B b ⊆ T b := by
    intro i hi
    apply (memTop _ _).mpr
    simpa only [Finset.insert_eq_of_mem hi] using hB b
  have tally (D : Finset I) :
      (∑ b, w b * ((B b ∩ D).card : ℝ)) ≤ (D.card : ℝ) := by
    have term (b : J) : (∑ i ∈ D, if i ∈ B b then w b else 0) =
        w b * ((B b ∩ D).card : ℝ) := by
      rw [← Finset.sum_filter]
      have he : D.filter (fun i => i ∈ B b) = B b ∩ D := by
        ext i
        simp [and_comm]
      rw [he]
      simp [mul_comm]
    calc
      _ = ∑ b, ∑ i ∈ D, if i ∈ B b then w b else 0 := by simp only [term]
      _ = ∑ i ∈ D, ∑ b, if i ∈ B b then w b else 0 := Finset.sum_comm
      _ ≤ ∑ _i ∈ D, (1 : ℝ) := Finset.sum_le_sum fun i _ => hload i
      _ = _ := by simp
  have groupMass (t : Finset I) : (∑ b, if T b = t then w b else 0) ≤ k := by
    let F := t.powerset.filter fun y => g y = false
    have hz : (∅ : Finset I) ∈ F := by simp [F, hzero]
    obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image F Finset.card ⟨∅, hz⟩
    have hyt : y ⊆ t := Finset.mem_powerset.mp (Finset.mem_filter.mp hy).1
    have hyv : g y = false := (Finset.mem_filter.mp hy).2
    let D := t \ y
    have hsens : D ⊆ Finset.univ.filter (fun i => i ∉ y ∧ g (insert i y) = true) := by
      intro i hi
      obtain ⟨hit, hiy⟩ := Finset.mem_sdiff.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiy, ?_⟩
      cases ee : g (insert i y) with
      | true => rfl
      | false =>
        have hsub : insert i y ⊆ t := Finset.insert_subset_iff.mpr ⟨hit, hyt⟩
        have hnew : insert i y ∈ F :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, ee⟩
        have hc := hmax _ hnew
        have hc' := Finset.card_insert_of_notMem hiy
        omega
    calc
      _ ≤ ∑ b, w b * ((B b ∩ D).card : ℝ) := by
        apply Finset.sum_le_sum
        intro b _
        by_cases ht : T b = t
        · rw [if_pos ht]
          have hns : ¬ B b ⊆ y := by
            intro hs
            have hh' : y ⊆ ucTop g (B b) := by
              change y ⊆ T b
              rwa [ht]
            have := (interval (B b) y (hB b) hs hh').1
            simp_all
          obtain ⟨i, hib, hiy⟩ := Finset.not_subset.mp hns
          have hit := incl b hib
          rw [ht] at hit
          have hiD : i ∈ B b ∩ D :=
            Finset.mem_inter.mpr ⟨hib, Finset.mem_sdiff.mpr ⟨hit,hiy⟩⟩
          have hc : 1 ≤ (B b ∩ D).card := Finset.card_pos.mpr ⟨i, hiD⟩
          exact le_mul_of_one_le_right (hw b) (by exact_mod_cast hc)
        · rw [if_neg ht]
          exact mul_nonneg (hw b) (Nat.cast_nonneg _)
      _ ≤ (D.card : ℝ) := tally D
      _ ≤ _ := le_trans (by exact_mod_cast Finset.card_le_card hsens) (hk y hyv)
  have bridge (a b : J) (hba : B b ⊆ T a) (hone : (B a ∩ (T b)ᶜ).card ≤ 1) :
      T a = T b := by
    let U := B b ∪ B a
    let V := U ∩ T b
    have hau : B a ⊆ U := Finset.subset_union_right
    have hut : U ⊆ T a := Finset.union_subset hba (incl a)
    obtain ⟨hgu, htu⟩ := interval (B a) U (hB a) hau hut
    have hbv : B b ⊆ V := by
      intro i hi
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hi, incl b hi⟩
    have hvt : V ⊆ T b := Finset.inter_subset_right
    obtain ⟨_, htv⟩ := interval (B b) V (hB b) hbv hvt
    change ucTop g U = T a at htu
    change ucTop g V = T b at htv
    have splitU : V ∪ (B a ∩ (T b)ᶜ) = U := by
      ext i
      have hb : i ∈ B b → i ∈ T b := fun hi => incl b hi
      simp only [V, U, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
      tauto
    by_cases he : B a ∩ (T b)ᶜ = ∅
    · have ev : V = U := by simpa [he] using splitU
      rw [ev] at htv
      exact htu.symm.trans htv
    · have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show (B a ∩ (T b)ᶜ).card = 1 by omega)
      have ev : insert i V = U := by
        rw [hi, Finset.union_comm] at splitU
        simpa using splitU
      have hiV : i ∈ ucTop g V := (memTop _ _).mpr (ev ▸ hgu)
      rw [htv] at hiV
      have him : i ∈ B a ∩ (T b)ᶜ := by rw [hi]; simp
      exact False.elim ((Finset.mem_compl.mp (Finset.mem_inter.mp him).2) hiV)
  have clearOf {s t : Finset I} (hz : (s ∩ tᶜ).card = 0) : s ⊆ t := by
    intro i hi
    by_contra hn
    have him : i ∈ s ∩ tᶜ := Finset.mem_inter.mpr ⟨hi, Finset.mem_compl.mpr hn⟩
    rw [Finset.card_eq_zero.mp hz] at him
    exact Finset.notMem_empty _ him
  let e (a b : J) : ℝ := ((B b ∩ (T a)ᶜ).card : ℝ)
  have out (a : J) : (∑ b, w b * e a b) ≤ h := (tally (T a)ᶜ).trans (hh a)
  have pairBound (a b : J) : 2 * w b ≤
      2 * (if T b = T a then w b else 0) + w b * e a b + w b * e b a := by
    by_cases he : T b = T a
    · rw [if_pos he]
      have h₁ : 0 ≤ e a b := Nat.cast_nonneg _
      have h₂ : 0 ≤ e b a := Nat.cast_nonneg _
      linarith [mul_nonneg (hw b) h₁, mul_nonneg (hw b) h₂]
    · have hn : 2 ≤ (B b ∩ (T a)ᶜ).card + (B a ∩ (T b)ᶜ).card := by
        by_contra! hlt
        by_cases hz : (B b ∩ (T a)ᶜ).card = 0
        · exact he (bridge a b (clearOf hz) (by omega)).symm
        · have hz' : (B a ∩ (T b)ᶜ).card = 0 := by omega
          exact he (bridge b a (clearOf hz') (by omega))
      have hr : (2 : ℝ) ≤ e a b + e b a := by dsimp only [e]; exact_mod_cast hn
      rw [if_neg he]
      nlinarith only [mul_nonneg (hw b) (sub_nonneg.mpr hr)]
  let W := ∑ b, w b
  have rowBound (a : J) :
      2 * W ≤ 2 * k + h + ∑ b, w b * e b a := by
    have hr := Finset.sum_le_sum (s := Finset.univ) (fun b _ => pairBound a b)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hr
    dsimp only [W]
    linarith [groupMass (T a), out a]
  have colBound : (∑ a, w a * ∑ b, w b * e b a) ≤ W * h := by
    calc
      _ = ∑ b, w b * ∑ a, w a * e b a := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ ≤ ∑ b, w b * h :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (out b) (hw b)
      _ = _ := by rw [← Finset.sum_mul]
  have big : W * (2 * W) ≤ W * (2 * k + h) + W * h := by
    calc
      _ = ∑ a, w a * (2 * W) := by rw [← Finset.sum_mul]
      _ ≤ ∑ a, w a * ((2 * k + h) + ∑ b, w b * e b a) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (rowBound a) (hw a)
      _ = W * (2 * k + h) + ∑ a, w a * ∑ b, w b * e b a := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, W]
      _ ≤ _ := add_le_add le_rfl colBound
  change W ≤ k + h
  by_contra! hlt
  have hW := lt_of_le_of_lt (add_nonneg hk₀ hh₀) hlt
  nlinarith only [big, mul_pos hW (sub_pos.mpr hlt)]

noncomputable def ucLower {I : Type} [DecidableEq I]
    (g : Finset I → Bool) (s : Finset I) (c : Bool) : Finset I :=
  s.filter fun i => g (s.erase i) = c

-- With zero-bit cost 1 and one-bit cost q, the two strict inequalities
-- exclude a second sensitive neighbor at a rejecting endpoint of a descent.
theorem fractional_bound_of_large_bit_weight
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (g : Finset I → Bool) (hzero : g ∅ = false)
    (B : J → Finset I) (hB : ∀ b, g (B b) = true)
    (w : J → ℝ) (hw : ∀ b, 0 ≤ w b)
    (hload : ∀ i, (∑ b, if i ∈ B b then w b else 0) ≤ 1)
    (L q : ℝ) (hL : 1 ≤ L) (hq : 0 < q)
    (hgap : L < 1 + q) (htwo : L < 2 * q)
    (hreject : ∀ s, g s = false →
      ((ucTop g s).card : ℝ) + q * ((ucLower g s true).card : ℝ) ≤ L)
    (haccept : ∀ s, g s = true →
      (((ucTop g s)ᶜ).card : ℝ) + q * ((ucLower g s false).card : ℝ) ≤ L * q) :
    (∑ b, w b) ≤ L ^ 2 := by
  classical
  have one (D : Finset I) (hn : D.Nonempty) : (1 : ℝ) ≤ D.card := by
    exact_mod_cast (show 1 ≤ D.card from Finset.card_pos.mpr hn)
  have topNonneg (s : Finset I) : 0 ≤ ((ucTop g s).card : ℝ) := Nat.cast_nonneg _
  have oneCost {s : Finset I} {i : I} (hi : i ∈ ucLower g s true) :
      q ≤ q * ((ucLower g s true).card : ℝ) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (one (ucLower g s true) ⟨i, hi⟩) hq.le
  have downEdge (s : Finset I) (i : I) (hi : i ∉ s) (hs : g s = true) :
      i ∈ ucLower g (insert i s) true := by
    simp [ucLower, hi, hs]
  have hiso (s : Finset I) (i : I) (hi : i ∉ s) (hs : g s = true)
      (hy : g (insert i s) = false) :
      (∀ j ∈ s, g ((insert i s).erase j) = false) ∧
      (∀ j, j ∉ insert i s → g (insert j (insert i s)) = false) := by
    have hid := downEdge s i hi hs
    have hb := hreject (insert i s) hy
    constructor
    · intro j hj
      cases he : g ((insert i s).erase j) with
      | false => rfl
      | true =>
        exfalso
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        have hjd : j ∈ ucLower g (insert i s) true :=
          Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hj, he⟩
        have hsub : ({j,i} : Finset I) ⊆ ucLower g (insert i s) true :=
          Finset.insert_subset_iff.mpr ⟨hjd, Finset.singleton_subset_iff.mpr hid⟩
        have hn : 2 ≤ (ucLower g (insert i s) true).card := by
          simpa [hji] using Finset.card_le_card hsub
        have hr : (2 : ℝ) ≤ (ucLower g (insert i s) true).card := by exact_mod_cast hn
        linarith only [hb, htwo, topNonneg (insert i s), mul_le_mul_of_nonneg_left hr hq.le]
    · intro j _
      cases he : g (insert j (insert i s)) with
      | false => rfl
      | true =>
        exfalso
        have hjt : j ∈ ucTop g (insert i s) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
        linarith only [hb, hgap, oneCost hid, one (ucTop g (insert i s)) ⟨j,hjt⟩]
  have hk (s : Finset I) (hs : g s = false) :
      ((Finset.univ.filter fun i => i ∉ s ∧ g (insert i s) = true).card : ℝ) ≤ L := by
    have hsub : (Finset.univ.filter fun i => i ∉ s ∧ g (insert i s) = true) ⊆
        ucTop g s := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩
    calc
      _ ≤ ((ucTop g s).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ L := by
        have hn : 0 ≤ ((ucLower g s true).card : ℝ) := Nat.cast_nonneg _
        linarith only [hreject s hs, mul_nonneg hq.le hn]
  have shrink (b : J) : ∃ t : Finset I,
      t ⊆ B b ∧ g t = true ∧ (ucLower g t false).Nonempty := by
    let F := (B b).powerset.filter fun t => g t = true
    have hm : B b ∈ F := by simp [F, hB b]
    obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image F Finset.card ⟨B b, hm⟩
    have hsub : t ⊆ B b := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
    have hgt : g t = true := (Finset.mem_filter.mp ht).2
    have hne : t ≠ ∅ := by
      intro he
      simpa [he, hzero] using hgt
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    refine ⟨t, hsub, hgt, ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩⟩⟩
    cases he : g (t.erase i) with
    | false => rfl
    | true =>
      have hmem : t.erase i ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hsub), he⟩
      have hc : t.card ≤ (t.erase i).card := hmin _ hmem
      rw [Finset.card_erase_of_mem hi] at hc
      have hp := Finset.card_pos.mpr ⟨i,hi⟩
      omega
  choose C hsub hC hdown using shrink
  have loads (i : I) : (∑ b, if i ∈ C b then w b else 0) ≤ 1 := by
    apply le_trans _ (hload i)
    apply Finset.sum_le_sum
    intro b _
    by_cases hi : i ∈ C b
    · simp [hi, hsub b hi]
    · by_cases hb : i ∈ B b <;> simp [hi, hb, hw b]
  have hL₀ : 0 ≤ L := le_trans zero_le_one hL
  have hpos := mul_nonneg hL₀ (sub_nonneg.mpr hL)
  have hh (b : J) : (((ucTop g (C b))ᶜ).card : ℝ) ≤ L * (L - 1) := by
    by_cases hem : (ucTop g (C b))ᶜ = ∅
    · simpa only [hem, Finset.card_empty, Nat.cast_zero] using hpos
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hem
    have hnot := Finset.mem_compl.mp hi
    have hy : g (insert i (C b)) = false := by
      cases he : g (insert i (C b)) with
      | false => rfl
      | true => exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
    have hiC : i ∉ C b := by
      intro hic
      simpa only [Finset.insert_eq_of_mem hic, hC b, Bool.true_ne_false] using hy
    have hqL : q ≤ L := by
      linarith only [hreject (insert i (C b)) hy, topNonneg (insert i (C b)),
        oneCost (downEdge (C b) i hiC (hC b))]
    have hc := mul_le_mul_of_nonneg_left (one (ucLower g (C b) false) (hdown b)) hq.le
    nlinarith only [hc, haccept (C b) (hC b),
      mul_le_mul_of_nonneg_right hqL (sub_nonneg.mpr hL)]
  have H := fractional_bound_of_isolated_descents g hzero hiso C hC w hw loads
    L (L * (L - 1)) hL₀ hpos hk hh
  nlinarith only [H]



end Problem
