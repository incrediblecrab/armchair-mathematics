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

namespace FracPack

theorem repeated_load {I : Type} {b : ℕ} (A : Fin b → Finset I)
    (t : ℕ) (i : I) :
    Fintype.card {j : Fin (b*t) // i ∈ A (finProdFinEquiv.symm j).1} =
      Fintype.card {j : Fin b // i ∈ A j} * t := by
  classical
  let e : Fin b × Fin t ≃ Fin (b*t) := finProdFinEquiv
  let E : {j : Fin (b*t) // i ∈ A (e.symm j).1} ≃
      {j : Fin b // i ∈ A j} × Fin t :=
    { toFun := fun j => (⟨(e.symm j.val).1,j.property⟩,(e.symm j.val).2)
      invFun := fun p => ⟨e (p.1.val,p.2),by simpa using p.1.property⟩
      left_inv := by
        intro j
        apply Subtype.ext
        simp
      right_inv := by
        rintro ⟨⟨j,hj⟩,l⟩
        apply Prod.ext
        · apply Subtype.ext
          simp
        · simp }
  simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_congr E

theorem integer_amplification {b d s : ℕ} (hd : 0 < d) (hb : d*s^2 < b)
    (reach : ℕ → ℕ → Prop) (start : ∀ m, reach m m)
    (step : ∀ v m, reach v m → reach (s*v) (b*(m/d))) (C : ℝ) :
    ∃ v m : ℕ, reach v m ∧ C*(v:ℝ)^2 < (m:ℝ) := by
  by_cases hs : s = 0
  · subst s
    have hb' : 0 < b := by simpa using hb
    have h := step d d (start d)
    refine ⟨0,b,by simpa [Nat.div_self hd] using h,?_⟩
    simpa using (show (0:ℝ) < (b:ℝ) by exact_mod_cast hb')
  have hs' : 0 < s := Nat.pos_of_ne_zero hs
  let R := s^2
  let A := d*R+1
  let M := d*A
  have hb' : d*R+1 ≤ b := hb
  have growth (k : ℕ) :
      d * (R^(k+1) * (A+(k+1))) ≤ b * (R^k * (A+k)) := by
    have hk : d*R ≤ A+k := by dsimp [A]; omega
    calc
      _ = R^k * ((d*R)*(A+k) + d*R) := by rw [pow_succ]; ring
      _ ≤ R^k * ((d*R)*(A+k) + (A+k)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left hk _)
      _ = (d*R+1) * (R^k * (A+k)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hb'
  have iter (k : ℕ) : ∃ m, reach (s^k*M) m ∧ d*(R^k*(A+k)) ≤ m := by
    induction k with
    | zero =>
      exact ⟨M,by simpa using start M,by simp [M]⟩
    | succ k ih =>
      obtain ⟨m,hr,hm⟩ := ih
      have hq : R^k*(A+k) ≤ m/d :=
        (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm d] using hm)
      refine ⟨b*(m/d),?_,(growth k).trans (Nat.mul_le_mul_left b hq)⟩
      simpa only [pow_succ,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using
        step _ _ hr
  obtain ⟨k,hk⟩ := exists_nat_gt (C*(M:ℝ)^2)
  obtain ⟨m,hr,hm⟩ := iter k
  have small : R^k*k ≤ m := by
    apply le_trans _ hm
    calc
      R^k*k ≤ R^k*(A+k) := Nat.mul_le_mul_left _ (by omega)
      _ = 1*(R^k*(A+k)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hd
  refine ⟨s^k*M,m,hr,?_⟩
  have hpos : 0 < (s:ℝ) := by exact_mod_cast hs'
  have hpow : ((s:ℝ)^k)^2 = ((s:ℝ)^2)^k := by
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
  calc
    C * ((s^k*M:ℕ):ℝ)^2 = ((s:ℝ)^2)^k * (C*(M:ℝ)^2) := by
      push_cast
      rw [mul_pow,hpow]
      ring
    _ < ((s:ℝ)^2)^k * (k:ℝ) := mul_lt_mul_of_pos_left hk (by positivity)
    _ ≤ (m:ℝ) := by dsimp [R] at small; exact_mod_cast small

end FracPack



end Problem
