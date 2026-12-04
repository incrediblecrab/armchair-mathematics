```lean
namespace AntichainDegree

variable {ι : Type*} [Fintype ι]

private def bits (x : Cube ι) : Finset ι :=
  Finset.univ.filter (fun i => x i = true)

private theorem mem_bits {x : Cube ι} {i : ι} :
    i ∈ bits x ↔ x i = true := by
  simp [bits]

private def HighZero (g : Cube ι → ℝ) (k : ℕ) : Prop :=
  ∀ s : Finset ι, k < s.card → fourierCoeff g s = 0

private theorem highDegree (g : Cube ι → ℝ) : HighZero g (fourierDegree g) := by
  classical
  intro s hs
  by_contra hn
  have h : s.card ≤ fourierDegree g := by
    unfold fourierDegree
    apply Finset.le_sup
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
  omega

private theorem highDot {g : Cube ι → ℝ} {k : ℕ} (hg : HighZero g k)
    (s : Finset ι) (hs : k < s.card) : ∑ x, g x * character s x = 0 := by
  have h := hg s hs
  change (Fintype.card (Cube ι) : ℝ)⁻¹ * _ = 0 at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

private def Aff (h : Cube ι → ℝ) : Prop :=
  ∃ a : ℝ, ∃ w : ι → ℝ, ∀ x, h x = a + ∑ i, w i * sign (x i)

private theorem highStep {g h : Cube ι → ℝ} {k : ℕ}
    (hg : HighZero g k) (hh : Aff h) :
    HighZero (fun x => g x * h x) (k + 1) := by
  classical
  obtain ⟨a, w, hw⟩ := hh
  intro s hs
  let t (i : ι) := if i ∈ s then s.erase i else insert i s
  have large (i : ι) : k < (t i).card := by
    by_cases hi : i ∈ s
    · simp only [t, if_pos hi, Finset.card_erase_of_mem hi]
      omega
    · simp [t, hi] <;> omega
  have toggle (i : ι) (x : Cube ι) :
      character (t i) x = sign (x i) * character s x := by
    by_cases hi : i ∈ s
    · have he : character s x = sign (x i) * character (s.erase i) x := by
        calc
          character s x = character (insert i (s.erase i)) x := by
            rw [Finset.insert_erase hi]
          _ = _ := by simp [character]
      simp only [t, if_pos hi]
      rw [he]
      cases hx : x i <;> simp [sign, hx]
    · simp [t, hi, character]
  have pt (x : Cube ι) :
      (g x * h x) * character s x =
        a * (g x * character s x) + ∑ i, w i * (g x * character (t i) x) := by
    rw [hw x]
    simp only [toggle, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      ring
  have hz : (∑ x : Cube ι, ∑ i, w i * (g x * character (t i) x)) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, fun i => highDot hg (t i) (large i), mul_zero,
      Finset.sum_const_zero]
  have h₀ := highDot hg s (by omega)
  change (Fintype.card (Cube ι) : ℝ)⁻¹ * (∑ x, (g x * h x) * character s x) = 0
  simp only [pt, Finset.sum_add_distrib, hz, add_zero, ← Finset.mul_sum, h₀, mul_zero]

private theorem highProd {α : Type*} {g : Cube ι → ℝ} {k : ℕ}
    (hg : HighZero g k) (u : Finset α) (h : α → Cube ι → ℝ)
    (hh : ∀ j ∈ u, Aff (h j)) :
    HighZero (fun x => g x * ∏ j ∈ u, h j x) (k + u.card) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using hg
  | @insert j u hj ih =>
    have h₁ := ih (fun i hi => hh i (Finset.mem_insert_of_mem hi))
    have h₂ := highStep h₁ (hh j (Finset.mem_insert_self _ _))
    simpa [hj, Nat.add_assoc, mul_assoc, mul_comm, mul_left_comm] using h₂

private theorem parity (x : Cube ι) :
    character Finset.univ x = (-1 : ℝ) ^ (bits x).card := by
  classical
  have h : (∏ i ∈ bits x, sign (x i)) = ∏ i, sign (x i) := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    cases hx : x i with
    | false => simp [sign]
    | true => exact (hi (mem_bits.mpr hx)).elim
  change (∏ i, sign (x i)) = _
  rw [← h]
  calc
    _ = ∏ _i ∈ bits x, (-1 : ℝ) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [sign, mem_bits.mp hi]
    _ = _ := by simp

private theorem pinAff (x : Cube ι) (i : ι) :
    Aff (fun y : Cube ι => if y i = x i then (1 : ℝ) else 0) := by
  classical
  refine ⟨1/2, fun j => if j = i then sign (x i)/2 else 0, ?_⟩
  intro y
  cases hx : x i <;> cases hy : y i <;> norm_num [ite_mul, sign, hx, hy]

private theorem isolatingCost {g : Cube ι → ℝ} {k : ℕ} (hg : HighZero g k)
    (x : Cube ι) (hx : g x ≠ 0) (u : Finset ι)
    (isol : ∀ y, g y ≠ 0 → (∀ i ∈ u, y i = x i) → y = x) :
    Fintype.card ι ≤ k + u.card := by
  classical
  by_contra! bad
  let h (i : ι) (y : Cube ι) : ℝ := if y i = x i then 1 else 0
  have hd := highProd hg u h (fun i _ => pinAff x i)
  have hz := highDot hd Finset.univ (by simpa using bad)
  change (∑ y : Cube ι, (g y * ∏ i ∈ u, h i y) * character Finset.univ y) = 0 at hz
  rw [Finset.sum_eq_single x] at hz
  · have eq : g x * (-1 : ℝ) ^ (bits x).card = 0 := by
      simpa [h, parity] using hz
    exact (mul_ne_zero hx (pow_ne_zero _ (by norm_num))) eq
  · intro y _ hne
    by_cases hy : g y = 0
    · simp [hy]
    · obtain ⟨i, hi, hdiff⟩ : ∃ i ∈ u, y i ≠ x i := by
        by_contra! he
        exact hne (isol y hy he)
      have hp : (∏ j ∈ u, h j y) = 0 :=
        Finset.prod_eq_zero hi (by simp [h, hdiff])
      simp [hp]
  · simp

private theorem layerAff (j : ℕ) :
    Aff (fun x : Cube ι => ((bits x).card : ℝ) - (j : ℝ)) := by
  classical
  refine ⟨(Fintype.card ι : ℝ)/2 - j, fun _ => -(1/2), ?_⟩
  intro x
  have cnt : ((bits x).card : ℝ) = ∑ i, if x i = true then (1 : ℝ) else 0 := by
    calc
      _ = ∑ _i ∈ bits x, (1 : ℝ) := by simp
      _ = _ := by unfold bits; rw [Finset.sum_filter]
  have bit (i : ι) : (if x i = true then (1 : ℝ) else 0) =
      1/2 + -(1/2) * sign (x i) := by
    cases hx : x i <;> norm_num [sign, hx]
  rw [cnt]
  simp only [bit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Applies in particular to the nonzero derivative in a least-weight relevant
coordinate of a monotone threshold gate: its pivotal inputs are an antichain. -/
theorem two_mul_card_le_three_mul_degree_of_antichain
    (g : Cube ι → ℝ) (nonneg : ∀ x, 0 ≤ g x) (nonzero : ∃ x, g x ≠ 0)
    (anti : ∀ x y, g x ≠ 0 → g y ≠ 0 →
      (∀ i, x i = true → y i = true) → x = y) :
    2 * Fintype.card ι ≤ 3 * fourierDegree g := by
  classical
  let m := Fintype.card ι
  let k := fourierDegree g
  have hg : HighZero g k := highDegree g
  -- Pinning either the ones or the zeros isolates the point.
  have layers (x : Cube ι) (hx : g x ≠ 0) :
      (bits x).card ∈ Finset.Icc (m-k) k := by
    have h₁ := isolatingCost hg x hx (bits x) (by
      intro y hy he
      apply Eq.symm
      apply anti x y hx hy
      intro i hi
      exact (he i (mem_bits.mpr hi)).trans hi)
    have h₂ := isolatingCost hg x hx (Finset.univ \ bits x) (by
      intro y hy he
      apply anti y x hy hx
      intro i hi
      by_contra hn
      have hnot : i ∉ bits x := fun hh => hn (mem_bits.mp hh)
      have eq := he i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
      exact hn (eq.symm.trans hi))
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at h₂
    have hb : (bits x).card ≤ Fintype.card ι := Finset.card_le_univ _
    apply Finset.mem_Icc.mpr
    dsimp only [m]
    omega
  obtain ⟨x, hx⟩ := nonzero
  by_contra! bad
  change 3*k < 2*m at bad
  -- Kill every possible occupied layer except that of x. The full parity
  -- coefficient on what remains cannot vanish, by nonnegativity.
  let u := (Finset.Icc (m-k) k).erase (bits x).card
  have hu : u.card = (k + 1 - (m-k)) - 1 := by
    simp only [u, Finset.card_erase_of_mem (layers x hx), Nat.card_Icc]
  have lx := (Finset.mem_Icc.mp (layers x hx)).1
  have ux := (Finset.mem_Icc.mp (layers x hx)).2
  have small : k + u.card < m := by omega
  let h (j : ℕ) (y : Cube ι) : ℝ := ((bits y).card : ℝ) - (j : ℝ)
  have hd := highProd hg u h (fun j _ => layerAff j)
  have hz := highDot hd Finset.univ (by simpa [m] using small)
  let c : ℝ := ∏ j ∈ u, h j x
  have hc : c ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hj' : j ≠ (bits x).card := (Finset.mem_erase.mp hj).1
    change ((bits x).card : ℝ) - (j : ℝ) ≠ 0
    apply sub_ne_zero.mpr
    exact_mod_cast hj'.symm
  have term (y : Cube ι) :
      (g y * ∏ j ∈ u, h j y) * character Finset.univ y =
        (if (bits y).card = (bits x).card then g y else 0) *
          (c * (-1 : ℝ)^(bits x).card) := by
    by_cases he : (bits y).card = (bits x).card
    · simp [he, h, c, parity, mul_assoc]
    · by_cases hy : g y = 0
      · simp [hy, he]
      · have hj : (bits y).card ∈ u := Finset.mem_erase.mpr ⟨he, layers y hy⟩
        have hp : (∏ j ∈ u, h j y) = 0 := Finset.prod_eq_zero hj (sub_self _)
        simp [he, hp]
  change (∑ y : Cube ι, (g y * ∏ j ∈ u, h j y) * character Finset.univ y) = 0 at hz
  simp only [term, ← Finset.sum_mul] at hz
  have pos : 0 < ∑ y : Cube ι, if (bits y).card = (bits x).card then g y else 0 := by
    apply Finset.sum_pos'
    · intro y _
      split_ifs <;> first | exact nonneg y | exact le_rfl
    · exact ⟨x, Finset.mem_univ _, by simpa using lt_of_le_of_ne (nonneg x) hx.symm⟩
  exact (mul_ne_zero pos.ne' (mul_ne_zero hc (pow_ne_zero _ (by norm_num)))) hz

end AntichainDegree
```
