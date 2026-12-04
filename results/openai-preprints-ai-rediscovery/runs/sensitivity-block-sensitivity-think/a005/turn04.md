```lean
namespace PackingFlux

noncomputable def load {I J : Type} [Fintype J]
    (w : J → ℝ) (A : J → Finset I) (i : I) : ℝ :=
  ∑ j, if i ∈ A j then w j else 0

def edge {I : Type} (f : (I → Bool) → Bool) (y : I → Bool) (i : I) : Prop :=
  f (flip y {i}) ≠ f y

noncomputable def cost {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (y : I → Bool) (v : I → Bool → ℝ) : ℝ :=
  ∑ i, if edge f y i then v i (y i) else 0

private noncomputable def toggle {I : Type} (i : I) (T : Finset I) : Finset I :=
  if i ∈ T then T.erase i else insert i T

private theorem toggle_self {I : Type} (i : I) (T : Finset I) :
    i ∈ toggle i T ↔ i ∉ T := by
  classical
  by_cases hi : i ∈ T <;> simp [toggle, hi]

private theorem toggle_other {I : Type} (T : Finset I) {i k : I} (hk : k ≠ i) :
    k ∈ toggle i T ↔ k ∈ T := by
  classical
  by_cases hi : i ∈ T <;> simp [toggle, hi, Finset.mem_erase, hk]

private theorem rebase {I : Type} (y : I → Bool) (i : I) (T : Finset I) :
    flip (flip y {i}) (toggle i T) = flip y T := by
  classical
  funext k
  by_cases hk : k = i
  · subst k
    by_cases hi : i ∈ T <;> simp [flip, toggle, hi]
  · by_cases hi : i ∈ T <;> simp [flip, toggle, hi, hk, Finset.mem_erase]

private theorem erase_flip {I : Type} (z : I → Bool) (T : Finset I)
    {i : I} (hi : i ∈ T) : flip z (T.erase i) = flip (flip z T) {i} := by
  classical
  funext k
  by_cases hk : k = i
  · subst k
    simp [flip, hi]
  · simp [flip, Finset.mem_erase, hk]

-- Minimize total load, but retain the original upper bound in every column.
-- At an insensitive base edge we can test both orientations of that column.
theorem stable_loads {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (x : I → Bool) (B : J → Finset I) (w : J → ℝ)
    (hs : ∀ j, f (flip x (B j)) ≠ f x) :
    ∃ (y : I → Bool) (A : J → Finset I), f y = f x ∧
      (∀ j, f (flip y (A j)) ≠ f y) ∧ (∀ i, load w A i ≤ load w B i) ∧
      ∀ i,
        (load w A i ≤ ∑ j, if i ∈ A j ∧ edge f (flip y (A j)) i then w j else 0) ∧
        (f (flip y {i}) = f y →
          load w A i ≤ ∑ j, if i ∉ A j ∧ edge f (flip y (A j)) i then w j else 0) := by
  classical
  let F : Finset ((I → Bool) × (J → Finset I)) :=
    Finset.univ.filter fun p => f p.1 = f x ∧
      (∀ j, f (flip p.1 (p.2 j)) ≠ f p.1) ∧ ∀ k, load w p.2 k ≤ load w B k
  have memF (z : I → Bool) (T : J → Finset I) : (z, T) ∈ F ↔
      f z = f x ∧ (∀ j, f (flip z (T j)) ≠ f z) ∧ ∀ k, load w T k ≤ load w B k := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
  have hx : (x, B) ∈ F := (memF x B).mpr ⟨rfl, hs, fun _ => le_rfl⟩
  obtain ⟨p, hp, hbest⟩ := Finset.exists_min_image F
    (fun p => ∑ k : I, load w p.2 k) ⟨_, hx⟩
  let y := p.1
  let A := p.2
  obtain ⟨hy, hA, hcap⟩ := (memF y A).mp hp
  have test (i : I) (z : I → Bool) (T : J → Finset I)
      (hz : f z = f y) (hT : ∀ j, flip z (T j) = flip y (A j))
      (hout : ∀ j k, k ≠ i → (k ∈ T j ↔ k ∈ A j)) :
      load w A i ≤ ∑ j, if i ∈ T j ∧ edge f (flip y (A j)) i then w j else 0 := by
    let V (j : J) := if edge f (flip y (A j)) i then T j else (T j).erase i
    have hval (j : J) : f (flip z (V j)) = f (flip y (A j)) := by
      by_cases he : edge f (flip y (A j)) i
      · rw [show V j = T j from if_pos he, hT j]
      · rw [show V j = (T j).erase i from if_neg he]
        by_cases hi : i ∈ T j
        · rw [erase_flip z (T j) hi, hT j]
          simpa [edge] using he
        · have hh : (T j).erase i = T j := by
            ext k
            by_cases hk : k = i
            · subst k
              simp [hi]
            · simp [Finset.mem_erase, hk]
          rw [hh, hT j]
    have hv (j : J) : f (flip z (V j)) ≠ f z := by
      rw [hval j, hz]
      exact hA j
    have vo (k : I) (hk : k ≠ i) : load w V k = load w A k := by
      unfold load
      apply Finset.sum_congr rfl
      intro j _
      have hm : k ∈ V j ↔ k ∈ A j := by
        by_cases he : edge f (flip y (A j)) i <;>
          simp [V, he, Finset.mem_erase, hk, hout j k hk]
      simp only [hm]
    have vi : load w V i =
        ∑ j, if i ∈ T j ∧ edge f (flip y (A j)) i then w j else 0 := by
      unfold load
      apply Finset.sum_congr rfl
      intro j _
      by_cases he : edge f (flip y (A j)) i <;> simp [V, he]
    apply le_of_not_gt
    intro hlt
    have hi : load w V i < load w A i := by
      rw [vi]
      exact hlt
    have weak (k : I) : load w V k ≤ load w A k := by
      by_cases hk : k = i
      · subst k
        exact hi.le
      · exact (vo k hk).le
    have hm := (memF z V).mpr ⟨hz.trans hy, hv, fun k => (weak k).trans (hcap k)⟩
    have hsum : (∑ k, load w V k) < ∑ k, load w A k :=
      Finset.sum_lt_sum (fun k _ => weak k) ⟨i, Finset.mem_univ _, hi⟩
    exact (not_lt_of_ge (hbest (z, V) hm)) hsum
  refine ⟨y, A, hy, hA, hcap, ?_⟩
  intro i
  constructor
  · exact test i y A rfl (fun _ => rfl) (fun _ _ _ => Iff.rfl)
  · intro he
    simpa only [toggle_self] using
      test i (flip y {i}) (fun j => toggle i (A j)) he
        (fun j => rebase y i (A j)) (fun j _ hk => toggle_other (A j) hk)

-- The same compressed packing works for every nonnegative price on oriented
-- coordinates. A nonsensitive base coordinate must pay for its load twice:
-- inside its incident blocks and outside them, at opposite bit values.
theorem fractional_volume_flux {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (x : I → Bool) (B : J → Finset I) (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∀ j, f (flip x (B j)) ≠ f x) :
    ∃ (y : I → Bool) (A : J → Finset I), f y = f x ∧
      (∀ j, f (flip y (A j)) ≠ f y) ∧ (∀ i, load w A i ≤ load w B i) ∧
      ∀ v : I → Bool → ℝ, (∀ i b, 0 ≤ v i b) →
        (∑ i, (v i false + v i true) * load w A i) ≤
          (∑ j, w j * cost f (flip y (A j)) v) +
          (∑ i, if edge f y i then v i (y i) * load w A i else 0) := by
  classical
  obtain ⟨y, A, hy, hA, hcap, hst⟩ := stable_loads f x B w hs
  refine ⟨y, A, hy, hA, hcap, ?_⟩
  intro v hv
  let insideMass (i : I) := ∑ j, if i ∈ A j ∧ edge f (flip y (A j)) i then w j else 0
  let outsideMass (i : I) := ∑ j, if i ∉ A j ∧ edge f (flip y (A j)) i then w j else 0
  let score (j : J) (i : I) :=
    w j * (if edge f (flip y (A j)) i then v i ((flip y (A j)) i) else 0)
  have splitCost (i : I) :
      v i (!(y i)) * insideMass i + v i (y i) * outsideMass i = ∑ j, score j i := by
    simp only [insideMass, outsideMass, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : i ∈ A j <;> by_cases he : edge f (flip y (A j)) i <;>
      simp [score, hi, he] <;> simp [flip, hi, mul_comm]
  have col (i : I) : (v i false + v i true) * load w A i ≤
      (∑ j, score j i) + (if edge f y i then v i (y i) * load w A i else 0) := by
    have hh : v i false + v i true = v i (!(y i)) + v i (y i) := by
      cases h : y i <;> simp [add_comm]
    rw [hh, add_mul, ← splitCost i]
    have h1 : v i (!(y i)) * load w A i ≤ v i (!(y i)) * insideMass i :=
      mul_le_mul_of_nonneg_left (hst i).1 (hv i _)
    by_cases he : edge f y i
    · rw [if_pos he]
      have hn : 0 ≤ outsideMass i := by
        apply Finset.sum_nonneg
        intro j _
        split
        · exact hw j
        · exact le_rfl
      exact add_le_add_right
        (h1.trans (le_add_of_nonneg_right (mul_nonneg (hv i _) hn))) _
    · rw [if_neg he, add_zero]
      have heq : f (flip y {i}) = f y := by simpa [edge] using he
      exact add_le_add h1 (mul_le_mul_of_nonneg_left ((hst i).2 heq) (hv i _))
  calc
    _ ≤ ∑ i, ((∑ j, score j i) +
        (if edge f y i then v i (y i) * load w A i else 0)) :=
      Finset.sum_le_sum (fun i _ => col i)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      congr 1
      simp only [score, cost, Finset.mul_sum]
      exact Finset.sum_comm

end PackingFlux
```
