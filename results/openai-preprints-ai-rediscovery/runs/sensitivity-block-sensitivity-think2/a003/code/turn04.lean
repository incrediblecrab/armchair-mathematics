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

namespace FractionalCriticalRows

noncomputable def load {I : Type} [Fintype I] (w : Finset I → ℝ) (i : I) : ℝ := by
  classical
  exact ∑ A ∈ Finset.univ.filter (fun A : Finset I => i ∈ A), w A

/-- Tighten a fractional packing without losing mass or increasing any coordinate
load. At any other input, refit each row by a fractional packing of unit
congestion inside that row. The weighted refit cannot gain mass. If it does
not lose mass, it must saturate *every coordinate of every positive row*. -/
theorem fractional_row_rigidity {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (w₀ : Finset I → ℝ) (W : ℝ)
    (hW : 0 < W) (h₀ : ∀ A, 0 ≤ w₀ A)
    (hs₀ : ∀ A, f (flip x A) = f x → w₀ A = 0)
    (hm₀ : (∑ A, w₀ A) = W) :
    ∃ (y : I → Bool) (w : Finset I → ℝ),
      (∀ A, 0 ≤ w A) ∧ (∀ A, f (flip y A) = f y → w A = 0) ∧
      (∑ A, w A) = W ∧ (∀ i, load w i ≤ load w₀ i) ∧
      ∀ (z : I → Bool) (v : Finset I → Finset I → ℝ),
        (∀ A T, 0 ≤ v A T) →
        (∀ A T, f (flip z T) = f z → v A T = 0) →
        (∀ A i, load (v A) i ≤ if i ∈ A then (1 : ℝ) else 0) →
        W ≤ (∑ A, w A * ∑ T, v A T) →
        (∑ A, w A * ∑ T, v A T) = W ∧
        ∀ A, 0 < w A → ∀ i ∈ A, load (v A) i = 1 := by
  classical
  let upper := fun (z : I → Bool) (A : Finset I) =>
    if f (flip z A) = f z then (0 : ℝ) else W
  let K := fun z : I → Bool =>
    Set.Icc (0 : Finset I → ℝ) (upper z) ∩
      ({u : Finset I → ℝ | (∑ A, u A) = W} ∩
       ⋂ i : I, {u : Finset I → ℝ | load u i ≤ load w₀ i})
  have make (z : I → Bool) (u : Finset I → ℝ) (hn : ∀ A, 0 ≤ u A)
      (hs : ∀ A, f (flip z A) = f z → u A = 0)
      (hm : (∑ A, u A) = W) (hl : ∀ i, load u i ≤ load w₀ i) : u ∈ K z := by
    refine ⟨⟨hn, ?_⟩, hm, Set.mem_iInter.mpr hl⟩
    intro A
    by_cases he : f (flip z A) = f z
    · simp [upper, he, hs A he]
    · have h : u A ≤ ∑ B, u B :=
        Finset.single_le_sum (fun B _ => hn B) (Finset.mem_univ A)
      simpa only [upper, if_neg he, hm] using h
  have hK (z : I → Bool) : IsCompact (K z) := by
    apply IsCompact.inter_right (isCompact_Icc)
    apply IsClosed.inter
    · exact isClosed_eq (by fun_prop) continuous_const
    · apply isClosed_iInter
      intro i
      exact isClosed_le (by unfold load; fun_prop) continuous_const
  have hAll : IsCompact (⋃ z, K z) := by
    first | exact isCompact_iUnion hK | exact?
  have hne : (⋃ z, K z).Nonempty :=
    ⟨w₀, Set.mem_iUnion.mpr ⟨x, make x w₀ h₀ hs₀ hm₀ (fun _ => le_rfl)⟩⟩
  let cost := fun u : Finset I → ℝ => ∑ i : I, load u i
  have hcont : Continuous cost := by
    unfold cost load
    fun_prop
  obtain ⟨w, hw, hmin⟩ := hAll.exists_isMinOn hne hcont.continuousOn
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hw
  have hwn : ∀ A, 0 ≤ w A := hy.1.1
  have hws (A : Finset I) (he : f (flip y A) = f y) : w A = 0 := by
    apply le_antisymm _ (hwn A)
    simpa only [upper, if_pos he] using hy.1.2 A
  have hwm : (∑ A, w A) = W := hy.2.1
  have hwl : ∀ i, load w i ≤ load w₀ i := Set.mem_iInter.mp hy.2.2
  refine ⟨y, w, hwn, hws, hwm, hwl, ?_⟩
  intro z v hvn hvs hcap hlarge
  let q := fun T : Finset I => ∑ A, w A * v A T
  let M := ∑ A, w A * ∑ T, v A T
  change W ≤ M at hlarge
  have hM : 0 < M := lt_of_lt_of_le hW hlarge
  have hqm : (∑ T, q T) = M := calc
    _ = ∑ A, ∑ T, w A * v A T := Finset.sum_comm
    _ = M := by simp only [M, Finset.mul_sum]
  have hqn (T : Finset I) : 0 ≤ q T :=
    Finset.sum_nonneg fun A _ => mul_nonneg (hwn A) (hvn A T)
  have hqs (T : Finset I) (he : f (flip z T) = f z) : q T = 0 := by
    simp [q, fun A => hvs A T he]
  have hsplit (i : I) : load q i = ∑ A, w A * load (v A) i := by
    unfold load
    simp only [q, Finset.mul_sum]
    exact Finset.sum_comm
  have hmask (i : I) :
      (∑ A : Finset I, w A * (if i ∈ A then (1 : ℝ) else 0)) = load w i := by
    simp only [load, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  have hql (i : I) : load q i ≤ load w i := by
    rw [hsplit, ← hmask]
    exact Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hcap A i) (hwn A)
  let t := W / M
  have ht : 0 ≤ t := div_nonneg hW.le hM.le
  have ht₁ : t ≤ 1 := (div_le_iff₀ hM).mpr (by simpa using hlarge)
  let u := fun T : Finset I => t * q T
  have hum : (∑ T, u T) = W := by
    change (∑ T, t * q T) = W
    rw [← Finset.mul_sum, hqm]
    exact div_mul_cancel₀ W hM.ne'
  have hul (i : I) : load u i = t * load q i := by
    simp only [load, u, Finset.mul_sum]
  have hunscaled (i : I) : load u i ≤ load q i := by
    rw [hul]
    have hn : 0 ≤ load q i := Finset.sum_nonneg fun A _ => hqn A
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht₁ hn
  have hule (i : I) : load u i ≤ load w i := (hunscaled i).trans (hql i)
  have hu : u ∈ ⋃ z', K z' := Set.mem_iUnion.mpr ⟨z, make z u
    (fun T => mul_nonneg ht (hqn T)) (fun T he => by simp [u, hqs T he])
    hum (fun i => (hule i).trans (hwl i))⟩
  have hcost : cost w ≤ cost u := by
    first
    | exact hmin hu
    | exact hmin u hu
    | exact hmin.le hu
    | exact (isMinOn_iff.mp hmin) u hu
  have heq (i : I) : load u i = load w i := by
    apply le_antisymm (hule i)
    by_contra! h
    exact (not_lt_of_ge hcost)
      (Finset.sum_lt_sum (fun j _ => hule j) ⟨i, Finset.mem_univ _, h⟩)
  have heqQ (i : I) : load q i = load w i :=
    le_antisymm (hql i) ((heq i).symm.le.trans (hunscaled i))
  constructor
  · change M = W
    by_contra hm
    have htlt : t < 1 := (div_lt_iff₀ hM).mpr
      (by simpa only [one_mul] using lt_of_le_of_ne hlarge (Ne.symm hm))
    have hex : ∃ A, 0 < w A := by
      by_contra! hn
      have hz : ∀ A, w A = 0 := fun A => le_antisymm (hn A) (hwn A)
      have hh : (0 : ℝ) = W := by simpa only [hz, Finset.sum_const_zero] using hwm
      exact hW.ne' hh.symm
    obtain ⟨A, hA⟩ := hex
    have hAN : A.Nonempty := by
      by_contra hn
      have ha := Finset.not_nonempty_iff_eq_empty.mp hn
      have hf : flip y A = y := by funext i; simp [ha, flip]
      exact hA.ne' (hws A (congrArg f hf))
    obtain ⟨i, hi⟩ := hAN
    have hpos : 0 < load w i := lt_of_lt_of_le hA
      (Finset.single_le_sum (fun B _ => hwn B)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hi⟩))
    have hlt : t * load w i < load w i := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right htlt hpos
    have h := heq i
    rw [hul, heqQ] at h
    exact hlt.ne h
  · intro A hA i hi
    have hle : load (v A) i ≤ 1 := by simpa only [if_pos hi] using hcap A i
    apply le_antisymm hle
    by_contra! hlt
    have hstrict : w A * load (v A) i < w A * (if i ∈ A then (1 : ℝ) else 0) := by
      simpa only [if_pos hi] using mul_lt_mul_of_pos_left hlt hA
    have hsum := Finset.sum_lt_sum
      (s := (Finset.univ : Finset (Finset I)))
      (fun B _ => mul_le_mul_of_nonneg_left (hcap B i) (hwn B))
      ⟨A, Finset.mem_univ _, hstrict⟩
    rw [← hsplit, hmask, heqQ] at hsum
    exact lt_irrefl _ hsum

end FractionalCriticalRows



end Problem
