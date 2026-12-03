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

-- A nearest point of A agrees with the query on every coordinate along
-- which the point can move without leaving A. The resulting boxes cover
-- the cube, including when a point has two or more exit directions.
private theorem ep_boundary_mass {I : Type} [Fintype I]
    (A : Finset (I → Bool)) (hne : A.Nonempty)
    (p : I → Bool → ℝ) (hp : ∀ i b, 0 ≤ p i b)
    (hnorm : ∀ i, (∑ b, p i b) = 1)
    (d : ℝ) (hd : 0 ≤ d)
    (hexit : ∀ y ∈ A,
      d ≤ ∏ i, if flip y {i} ∈ A then 1 else p i (y i)) :
    d ≤ ∑ y ∈ A, ∏ i, p i (y i) := by
  classical
  let k (y : I → Bool) (i : I) (b : Bool) : ℝ :=
    if flip y {i} ∈ A ∧ b ≠ y i then 0 else p i b
  let box (y : I → Bool) : ℝ :=
    ∏ i, if flip y {i} ∈ A then p i (y i) else 1
  have hk (y : I → Bool) (i : I) (b : Bool) : 0 ≤ k y i b := by
    dsimp [k]
    split_ifs <;> first | exact le_rfl | exact hp _ _
  have covered (z : I → Bool) :
      (∏ i, p i (z i)) ≤ ∑ y ∈ A, ∏ i, k y i (z i) := by
    let D (v : I → Bool) := Finset.univ.filter fun i => z i ≠ v i
    obtain ⟨y, hy, hmin⟩ :=
      Finset.exists_min_image A (fun v => (D v).card) hne
    have fixed_bit (i : I) : ¬ (flip y {i} ∈ A ∧ z i ≠ y i) := by
      rintro ⟨hstep, hnebit⟩
      have hb : z i = !(y i) := by
        cases e : z i <;> cases e' : y i <;> simp_all
      have herase : D (flip y {i}) = (D y).erase i := by
        ext j
        by_cases h : j = i
        · subst j
          simp [D, flip, hb]
        · simp [D, flip, h]
      have hi : i ∈ D y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnebit⟩
      have h := hmin _ hstep
      change (D y).card ≤ (D (flip y {i})).card at h
      rw [herase, Finset.card_erase_of_mem hi] at h
      have hpos := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    calc
      (∏ i, p i (z i)) = ∏ i, k y i (z i) := by
        apply Finset.prod_congr rfl
        intro i _
        simp [k, fixed_bit i]
      _ ≤ ∑ v ∈ A, ∏ i, k v i (z i) :=
        Finset.single_le_sum (fun v _ => Finset.prod_nonneg fun i _ => hk v i _) hy
  have hbox (y : I → Bool) : (∑ z : I → Bool, ∏ i, k y i (z i)) = box y := by
    rw [← Fintype.prod_sum]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : flip y {i} ∈ A
    · cases e : y i <;> simp [k, h, e, Fintype.sum_bool]
    · simpa [k, h] using hnorm i
  have hcover : 1 ≤ ∑ y ∈ A, box y := by
    calc
      (1 : ℝ) = ∑ z : I → Bool, ∏ i, p i (z i) := by
        rw [← Fintype.prod_sum]
        simp [hnorm]
      _ ≤ ∑ z : I → Bool, ∑ y ∈ A, ∏ i, k y i (z i) :=
        Finset.sum_le_sum fun z _ => covered z
      _ = ∑ y ∈ A, box y := by rw [Finset.sum_comm]; simp only [hbox]
  calc
    d = d * 1 := (mul_one _).symm
    _ ≤ d * ∑ y ∈ A, box y := mul_le_mul_of_nonneg_left hcover hd
    _ = ∑ y ∈ A, d * box y := by rw [Finset.mul_sum]
    _ ≤ ∑ y ∈ A, ∏ i, p i (y i) := by
      apply Finset.sum_le_sum
      intro y hy
      have hb : 0 ≤ box y := by
        apply Finset.prod_nonneg
        intro i _
        split_ifs <;> first | exact hp _ _ | exact zero_le_one
      calc
        d * box y ≤ (∏ i, if flip y {i} ∈ A then 1 else p i (y i)) * box y :=
          mul_le_mul_of_nonneg_right (hexit y hy) hb
        _ = ∏ i, p i (y i) := by
          unfold box
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro i _
          by_cases h : flip y {i} ∈ A <;> simp [h]

noncomputable def epPin {I : Type} (S : Finset I) (x z : I → Bool) : I → Bool :=
  fun i => if i ∈ S then x i else z i

-- For an irredundant certificate S, charge each pinned coordinate j by
-- its cost times a lower bound on the product of the other exit-bit
-- probabilities at an opposite endpoint. At uniform bias, at most two
-- other exits permit d j = 1/4; the statement retains the actual bit
-- polarities and allows a different bias at every coordinate.
theorem biased_certificate_charge {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (S : Finset I)
    (hcert : ∀ z, f (epPin S x z) = f x)
    (hessential : ∀ j ∈ S, ∃ z, f (flip (epPin S x z) {j}) ≠ f x)
    (p : I → Bool → ℝ) (hp : ∀ i b, 0 ≤ p i b)
    (hnorm : ∀ i, (∑ b, p i b) = 1)
    (a d : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 ≤ d i)
    (R : ℝ)
    (hbase : ∀ y, f y = f x →
      (∑ i ∈ Finset.univ.filter (fun i => y i = x i ∧ f (flip y {i}) ≠ f y),
        a i) ≤ R)
    (hopp : ∀ y j, f y ≠ f x → y j ≠ x j → f (flip y {j}) = f x →
      d j ≤ ∏ i, if i ≠ j ∧ f (flip y {i}) ≠ f y then p i (y i) else 1) :
    (∑ j ∈ S, d j * a j) ≤ R := by
  classical
  let v (j : I) (z : I → Bool) := flip (epPin S x z) {j}
  let A (j : I) := Finset.univ.filter fun z => f (v j z) ≠ f x
  let mass (z : I → Bool) := ∏ i, p i (z i)
  have memA (j : I) (z : I → Bool) : z ∈ A j ↔ f (v j z) ≠ f x := by
    simp [A]
  have hp1 (i : I) (b : Bool) : p i b ≤ 1 := by
    rw [← hnorm i]
    exact Finset.single_le_sum (fun t _ => hp i t) (Finset.mem_univ b)
  have hmass (j : I) (hj : j ∈ S) : d j ≤ ∑ z ∈ A j, mass z := by
    obtain ⟨z₀, hz₀⟩ := hessential j hj
    apply ep_boundary_mass (A j) ⟨z₀, (memA j z₀).mpr hz₀⟩ p hp hnorm (d j) (hd j)
    intro z hz
    have hv := (memA j z).mp hz
    have hvj : v j z j ≠ x j := by
      cases e : x j <;> simp [v, flip, epPin, hj, e]
    have hback : flip (v j z) {j} = epPin S x z := by
      funext i
      by_cases h : i = j <;> simp [v, flip, h]
    apply le_trans (hopp (v j z) j hv hvj (hback ▸ hcert z))
    apply Finset.prod_le_prod
    · intro i _
      split_ifs <;> first | exact hp _ _ | exact zero_le_one
    intro i _
    by_cases h : flip z {i} ∈ A j
    · rw [if_pos h]
      split_ifs <;> first | exact hp1 _ _ | exact le_rfl
    · have hfree : i ∉ S := by
        intro hi
        have hpin : epPin S x (flip z {i}) = epPin S x z := by
          funext l
          by_cases hl : l ∈ S
          · simp [epPin, hl]
          · have hli : l ≠ i := by rintro rfl; exact hl hi
            simp [epPin, hl, flip, hli]
        apply h
        apply (memA j _).mpr
        simpa only [v, hpin] using hv
      have hij : i ≠ j := by rintro rfl; exact hfree hj
      have hcomm : v j (flip z {i}) = flip (v j z) {i} := by
        funext l
        by_cases hl : l = i
        · subst l
          simp [v, epPin, flip, hij, hfree]
        · simp [v, epPin, flip, hl]
      have hret : f (v j (flip z {i})) = f x := by
        by_contra he
        exact h ((memA j _).mpr he)
      have hsens : f (flip (v j z) {i}) ≠ f (v j z) := by
        rw [← hcomm, hret]
        exact Ne.symm hv
      simp [h, hij, hsens, v, flip, epPin, hfree]
  have hrow (z : I → Bool) :
      (∑ j ∈ S, if z ∈ A j then a j else 0) ≤ R := by
    rw [← Finset.sum_filter]
    apply le_trans _ (hbase (epPin S x z) (hcert z))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j h
      obtain ⟨hj, hz⟩ := Finset.mem_filter.mp h
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, by simp [epPin, hj], ?_⟩
      rw [hcert z]
      exact (memA j z).mp hz
    · exact fun j _ _ => ha j
  have total : (∑ z, mass z) = 1 := by
    unfold mass
    rw [← Fintype.prod_sum]
    simp [hnorm]
  calc
    (∑ j ∈ S, d j * a j) ≤ ∑ j ∈ S, (∑ z ∈ A j, mass z) * a j :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hmass j hj) (ha j)
    _ = ∑ j ∈ S, ∑ z, mass z * (if z ∈ A j then a j else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      have e : (Finset.univ.filter fun z => z ∈ A j) = A j := by ext z; simp
      calc
        _ = ∑ z ∈ (Finset.univ.filter fun z => z ∈ A j), mass z * a j := by
          rw [e, Finset.sum_mul]
        _ = _ := by rw [Finset.sum_filter]; simp only [mul_ite, mul_zero]
    _ = ∑ z, mass z * (∑ j ∈ S, if z ∈ A j then a j else 0) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ z, mass z * R :=
      Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (hrow z) (Finset.prod_nonneg fun i _ => hp i (z i))
    _ = R := by rw [← Finset.sum_mul, total, one_mul]



end Problem
