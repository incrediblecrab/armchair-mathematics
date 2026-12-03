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

open scoped Classical BigOperators

namespace ConflictPacking

noncomputable section

private theorem extract_family {J : Type} [Fintype J] (D : J → J → Prop)
    (diag : ∀ j, D j j) (sym : ∀ j h, D j h → D h j)
    (w v : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hv : ∀ j, 0 ≤ v j)
    (budget : ∀ j, v j * (∑ h ∈ Finset.univ.filter (D j), w h) ≤ 1)
    (T : Finset J) :
    ∃ U ⊆ T, (∀ j ∈ U, ∀ h ∈ U, j ≠ h → ¬ D j h) ∧
      (∑ h ∈ T, w h * v h) ≤ (U.card : ℝ) := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hn : T.Nonempty
    · obtain ⟨p, hp, hmax⟩ := T.exists_max_image v hn
      let V := T.filter (fun h => ¬ D p h)
      have sub : V ⊆ T := Finset.filter_subset _ _
      have pout : p ∉ V := fun h => (Finset.mem_filter.mp h).2 (diag p)
      have lt : V ⊂ T := lt_of_le_of_ne sub (fun e => pout (e.symm ▸ hp))
      obtain ⟨U, hu, sep, paid⟩ := ih V lt
      have pu : p ∉ U := fun h => pout (hu h)
      refine ⟨insert p U, ?_, ?_, ?_⟩
      · intro h hh
        rcases Finset.mem_insert.mp hh with e | hU
        · exact e ▸ hp
        · exact sub (hu hU)
      · intro j hj h hh ne
        rcases Finset.mem_insert.mp hj with ej | uj
        · rcases Finset.mem_insert.mp hh with eh | uh
          · exact (ne (ej.trans eh.symm)).elim
          · rw [ej]
            exact (Finset.mem_filter.mp (hu uh)).2
        · rcases Finset.mem_insert.mp hh with eh | uh
          · rw [eh]
            exact fun d => (Finset.mem_filter.mp (hu uj)).2 (sym _ _ d)
          · exact sep j uj h uh ne
      · let N := T.filter (D p)
        have hpart : (∑ h ∈ T, w h * v h) =
            (∑ h ∈ V, w h * v h) + ∑ h ∈ N, w h * v h := by
          simp only [V, N, Finset.sum_filter, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro h _
          by_cases d : D p h <;> simp [d]
        have ns : N ⊆ Finset.univ.filter (D p) := by
          intro h hh
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2⟩
        have charge : (∑ h ∈ N, w h * v h) ≤ 1 := by
          calc
            _ ≤ ∑ h ∈ N, w h * v p := Finset.sum_le_sum fun h hh =>
              mul_le_mul_of_nonneg_left (hmax _ (Finset.mem_filter.mp hh).1) (hw h)
            _ = v p * (∑ h ∈ N, w h) := by rw [Finset.mul_sum]; simp only [mul_comm]
            _ ≤ v p * (∑ h ∈ Finset.univ.filter (D p), w h) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg ns (fun h _ _ => hw h)) (hv p)
            _ ≤ 1 := budget p
        rw [hpart, Finset.card_insert_of_notMem pu, Nat.cast_add, Nat.cast_one]
        exact add_le_add paid charge
    · have e := Finset.not_nonempty_iff_eq_empty.mp hn
      subst T
      exact ⟨∅, by simp, by simp, by simp⟩

private theorem compatible_card {I J : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (k : ℕ)
    (same : ∀ y, f y = f x → sensitivityAt f y ≤ k)
    (B S : J → Finset I)
    (cert : ∀ j (y : I → Bool),
      (∀ i ∈ S j, y i = flip x (B j) i) → f y ≠ f x)
    (T : Finset J)
    (sep : ∀ j ∈ T, ∀ h ∈ T, j ≠ h → ¬ ∃ i ∈ S j, i ∈ B h) :
    T.card ≤ k := by
  classical
  let U := T.biUnion B
  let V := U.powerset.filter fun A => f (flip x A) = f x
  have e : flip x (∅ : Finset I) = x := by funext i; simp [flip]
  have hn : V.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), congrArg f e⟩⟩
  obtain ⟨A, hA, hmax⟩ := V.exists_max_image Finset.card hn
  have sub : A ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  have val : f (flip x A) = f x := (Finset.mem_filter.mp hA).2
  have edge (i : I) (hi : i ∈ U) (ho : i ∉ A) :
      f (flip (flip x A) {i}) ≠ f (flip x A) := by
    have eq : flip (flip x A) {i} = flip x (insert i A) := by
      funext l
      by_cases h : l = i
      · subst l
        simp [flip, ho]
      · simp [flip, h]
    rw [eq, val]
    intro bad
    have ins : insert i A ∈ V := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr ?_, bad⟩
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hm
      · exact hi
      · exact sub hm
    have cap := hmax _ ins
    rw [Finset.card_insert_of_notMem ho] at cap
    omega
  have hit (j : J) (hj : j ∈ T) : ∃ i ∈ S j, i ∈ B j ∧ i ∉ A := by
    by_contra! hall
    apply (cert j (flip x A) ?_) val
    intro i hi
    by_cases hb : i ∈ B j
    · simp [flip, hb, hall i hi hb]
    · have ho : i ∉ A := by
        intro ha
        obtain ⟨l, hl, hil⟩ := Finset.mem_biUnion.mp (show i ∈ T.biUnion B from sub ha)
        by_cases he : j = l
        · subst l
          exact hb hil
        · exact sep j hj l hl he ⟨i, hi, hil⟩
      simp [flip, hb, ho]
  let pick (j : ↥T) : I := Classical.choose (hit j j.property)
  have spec (j : ↥T) : pick j ∈ S j ∧ pick j ∈ B j ∧ pick j ∉ A :=
    Classical.choose_spec (hit j j.property)
  calc
    T.card = T.attach.card := by simp
    _ ≤ sensitivityAt f (flip x A) := by
      unfold sensitivityAt
      apply Finset.card_le_card_of_injOn pick
      · intro j _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, edge _
          (Finset.mem_biUnion.mpr ⟨j.val, j.property, (spec j).2.1⟩) (spec j).2.2⟩
      · intro j _ l _ he
        by_contra ne
        have hne : j.val ≠ l.val := fun h => ne (Subtype.ext h)
        exact sep j j.property l l.property hne
          ⟨pick j, (spec j).1, he.symm ▸ (spec l).2.1⟩
    _ ≤ k := same _ val

set_option maxHeartbeats 2000000 in
theorem fractional_certificate_conflict_bound {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (x : I → Bool) (k : ℕ)
    (same : ∀ y, f y = f x → sensitivityAt f y ≤ k)
    (B S : J → Finset I) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (cert : ∀ j (y : I → Bool),
      (∀ i ∈ S j, y i = flip x (B j) i) → f y ≠ f x)
    (load : ∀ i, (∑ j : J, if i ∈ B j then w j else 0) ≤ 1) :
    (∑ j, w j) ^ 2 ≤ (k : ℝ) *
      (2 * (∑ j, w j * ((S j).card : ℝ)) - ∑ j, (w j) ^ 2) := by
  classical
  cases isEmpty_or_nonempty J with
  | inl he =>
    letI := he
    simp
  | inr he =>
    obtain ⟨j₀⟩ := he
    have hk := compatible_card f x k same B S cert {j₀} (by
      intro j hj h hh ne
      simp only [Finset.mem_singleton] at hj hh
      exact (ne (hj.trans hh.symm)).elim)
    have hk₁ : 1 ≤ k := by simpa only [Finset.card_singleton] using hk
    have hkpos : 0 < k := by omega
    have kp : 0 < (k : ℝ) := by exact_mod_cast hkpos
    let H (j h : J) : Prop := ∃ i ∈ S j, i ∈ B h
    let D (j h : J) : Prop := H j h ∨ H h j
    have self (j : J) : H j j := by
      by_contra hn
      apply (cert j x ?_) rfl
      intro i hi
      have ho : i ∉ B j := fun hb => hn ⟨i, hi, hb⟩
      simp [flip, ho]
    have loop (j : J) : D j j := Or.inl (self j)
    let M (j : J) := ∑ h ∈ Finset.univ.filter (D j), w h
    have dominates (j : J) : w j ≤ M j := by
      exact Finset.single_le_sum (fun h _ => hw h)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, loop j⟩)
    let v (j : J) := (M j)⁻¹
    have hv (j : J) : 0 ≤ v j := inv_nonneg.mpr ((hw j).trans (dominates j))
    have budget (j : J) : v j * M j ≤ 1 := by
      by_cases h : M j = 0 <;> simp [v, h]
    obtain ⟨T, _, sep, paid⟩ := extract_family D loop
      (fun _ _ h => Or.elim h Or.inr Or.inl) w v hw hv budget Finset.univ
    have card := compatible_card f x k same B S cert T
      (fun j hj h hh ne d => sep j hj h hh ne (Or.inl d))
    have price : (∑ j, w j * v j) ≤ (k : ℝ) := paid.trans (by exact_mod_cast card)
    have cancel (j : J) : w j * v j * M j = w j := by
      by_cases h : M j = 0
      · have hz : w j = 0 := le_antisymm (by simpa only [h] using dominates j) (hw j)
        simp [hz]
      · simp [v, mul_assoc, h]
    let W := ∑ j, w j
    let E := ∑ j, w j * M j
    let u := W / (k : ℝ)
    have point (j : J) : 2 * u * w j ≤ w j * M j + u ^ 2 * (w j * v j) := by
      calc
        _ = 2 * u * (w j * v j * M j) := by rw [cancel]
        _ ≤ (w j * v j * M j) * M j + u ^ 2 * (w j * v j) := by
          nlinarith only [mul_nonneg (mul_nonneg (hw j) (hv j)) (sq_nonneg (M j - u))]
        _ = _ := by rw [cancel]
    have quad : 2 * u * W ≤ E + u ^ 2 * (k : ℝ) := by
      calc
        _ = ∑ j, 2 * u * w j := by simp only [W, Finset.mul_sum]
        _ ≤ ∑ j, (w j * M j + u ^ 2 * (w j * v j)) :=
          Finset.sum_le_sum fun j _ => point j
        _ = E + u ^ 2 * (∑ j, w j * v j) := by
          simp only [E, Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left price (sq_nonneg u)) _
    have cs : W ^ 2 ≤ (k : ℝ) * E := by
      have hu : u * (k : ℝ) = W := div_mul_cancel₀ _ kp.ne'
      rw [← hu] at quad ⊢
      nlinarith only [mul_le_mul_of_nonneg_right quad kp.le]
    let row (j : J) := ∑ h : J, if H j h then w h else 0
    let col (j : J) := ∑ h : J, if H h j then w h else 0
    have mass (j : J) : M j + w j ≤ row j + col j := by
      calc
        _ = (∑ h : J, if D j h then w h else 0) +
            (∑ h : J, if h = j then w h else 0) := by simp [M, Finset.sum_filter]
        _ ≤ _ := by
          simp only [row, col, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro h _
          by_cases e : h = j
          · subst h
            simp [D, self j]
          · by_cases a : H j h <;> by_cases b : H h j <;>
              simp [D, a, b, e, hw h] <;> linarith [hw h]
    have swap : (∑ j, w j * col j) = ∑ j, w j * row j := by
      simp only [col, row, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro h _
      by_cases d : H j h <;> simp [d, mul_comm]
    have rowCap (j : J) : row j ≤ ((S j).card : ℝ) := by
      calc
        _ ≤ ∑ h : J, ∑ i ∈ S j, if i ∈ B h then w h else 0 := by
          apply Finset.sum_le_sum
          intro h _
          have nn (i : I) (_ : i ∈ S j) : 0 ≤ (if i ∈ B h then w h else 0) := by
            split <;> simp [hw h]
          by_cases d : H j h
          · rw [if_pos d]
            obtain ⟨i, hi, hb⟩ := d
            simpa only [if_pos hb] using Finset.single_le_sum nn hi
          · rw [if_neg d]
            exact Finset.sum_nonneg nn
        _ = ∑ i ∈ S j, ∑ h : J, if i ∈ B h then w h else 0 := Finset.sum_comm
        _ ≤ ∑ _i ∈ S j, (1 : ℝ) := Finset.sum_le_sum fun i _ => load i
        _ = _ := by simp
    have cost : E + (∑ j, (w j) ^ 2) ≤ 2 * ∑ j, w j * ((S j).card : ℝ) := by
      calc
        _ = ∑ j, w j * (M j + w j) := by
          simp only [E, mul_add, pow_two, Finset.sum_add_distrib]
        _ ≤ ∑ j, w j * (row j + col j) := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (mass j) (hw j)
        _ = 2 * ∑ j, w j * row j := by
          simp only [mul_add, Finset.sum_add_distrib, swap, two_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (rowCap j) (hw j))
          (by norm_num)
    exact cs.trans (mul_le_mul_of_nonneg_left (by linarith only [cost]) kp.le)

end
end ConflictPacking



end Problem
