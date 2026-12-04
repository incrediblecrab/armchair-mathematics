```lean
namespace IncidenceBudget

def mark (c z : Bool) : ℝ := if z = c then 1 else 0

noncomputable def mass {G I : Type} [Fintype G]
    (c : Bool) (f : (I → Bool) → Bool) (X : G → I → Bool) : ℝ :=
  ∑ g, mark c (f (X g))

noncomputable def density {G I : Type} [Fintype G]
    (c : Bool) (f : (I → Bool) → Bool) (X : G → I → Bool) : ℝ :=
  mass c f X / (Fintype.card G : ℝ)

-- A frame g samples the source. Its j-th flip reaches a target sampled with
-- the same uniform law, because tr j is a permutation of the whole frame space.
theorem mass_row {G I J : Type} [Fintype G] [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (c : Bool) (k : ℕ) (hs : sensitivity f ≤ k)
    (X : G → I → Bool) (T : J → G → I → Bool)
    (d : G → J → I) (tr : J → Equiv.Perm G)
    (inj : ∀ g, Function.Injective (d g))
    (step : ∀ g j, flip (X g) {d g j} = T j (tr j g)) :
    ∑ j, (mass c f (T j) - mass c f X) ≤
      (k : ℝ) * ((Fintype.card G : ℝ) - mass c f X) := by
  classical
  have point (g : G) :
      ∑ j, (mark c (f (flip (X g) {d g j})) - mark c (f (X g))) ≤
        (k : ℝ) * (1 - mark c (f (X g))) := by
    by_cases h : f (X g) = c
    · simp only [show mark c (f (X g)) = 1 from if_pos h, sub_self, mul_zero]
      apply Finset.sum_nonpos
      intro j _
      apply sub_nonpos.mpr
      unfold mark
      split <;> norm_num
    · let U := Finset.univ.filter fun j => f (flip (X g) {d g j}) = c
      have sub : U.image (d g) ⊆ Finset.univ.filter
          (fun i => f (flip (X g) {i}) ≠ f (X g)) := by
        intro i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        have hc : f (flip (X g) {d g j}) = c := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => h (e.symm.trans hc)⟩
      have bound : U.card ≤ k := calc
        U.card = (U.image (d g)).card := (Finset.card_image_of_injective _ (inj g)).symm
        _ ≤ sensitivityAt f (X g) := Finset.card_le_card sub
        _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)
        _ ≤ k := hs
      have hsum : ∑ j, mark c (f (flip (X g) {d g j})) = (U.card : ℝ) := by
        rw [show (U.card : ℝ) = ∑ _j ∈ U, (1 : ℝ) by simp]
        simp only [U, Finset.sum_filter, mark]
      simp only [show mark c (f (X g)) = 0 from if_neg h, sub_zero, mul_one, hsum]
      exact_mod_cast bound
  have marginal (j : J) :
      ∑ g, mark c (f (flip (X g) {d g j})) = ∑ g, mark c (f (T j g)) := by
    calc
      _ = ∑ g, mark c (f (T j (tr j g))) := by simp only [step]
      _ = _ := Equiv.sum_comp (tr j) (fun g => mark c (f (T j g)))
  calc
    _ = ∑ j, ∑ g, (mark c (f (flip (X g) {d g j})) - mark c (f (X g))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_sub_distrib, marginal]
      rfl
    _ = ∑ g, ∑ j, (mark c (f (flip (X g) {d g j})) - mark c (f (X g))) :=
      Finset.sum_comm
    _ ≤ ∑ g, (k : ℝ) * (1 - mark c (f (X g))) :=
      Finset.sum_le_sum fun g _ => point g
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_sub_distrib]; simp [mass]

theorem density_row {G I J : Type} [Fintype G] [Nonempty G] [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (c : Bool) (k : ℕ) (hs : sensitivity f ≤ k)
    (X : G → I → Bool) (T : J → G → I → Bool)
    (d : G → J → I) (tr : J → Equiv.Perm G)
    (inj : ∀ g, Function.Injective (d g))
    (step : ∀ g j, flip (X g) {d g j} = T j (tr j g)) :
    ∑ j, (density c f (T j) - density c f X) ≤ (k : ℝ) * (1 - density c f X) := by
  have hc : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold density
  simp_rw [← sub_div]
  rw [← Finset.sum_div]
  apply (div_le_iff₀ hc).2
  calc
    _ ≤ _ := mass_row f c k hs X T d tr inj step
    _ = _ := by field_simp [ne_of_gt hc] <;> ring

def TwoBatch {G I : Type} (m n : ℕ) (X A B : G → I → Bool) : Prop :=
  ∃ (d : G → (Fin m ⊕ Fin n) → I) (tr : (Fin m ⊕ Fin n) → Equiv.Perm G),
    (∀ g, Function.Injective (d g)) ∧ ∀ g j,
      flip (X g) {d g j} =
        (Sum.elim (fun _ : Fin m => A) (fun _ : Fin n => B) j) (tr j g)

theorem two_row {G I : Type} [Fintype G] [Nonempty G] [Fintype I]
    {m n : ℕ} {X A B : G → I → Bool} (b : TwoBatch m n X A B)
    (f : (I → Bool) → Bool) (c : Bool) (k : ℕ) (hs : sensitivity f ≤ k) :
    (m : ℝ) * (density c f A - density c f X) +
      (n : ℝ) * (density c f B - density c f X) ≤ (k : ℝ) * (1 - density c f X) := by
  obtain ⟨d, tr, inj, step⟩ := b
  simpa [Fintype.sum_sum_type, nsmul_eq_mul] using
    density_row f c k hs X (Sum.elim (fun _ : Fin m => A) (fun _ : Fin n => B))
      d tr inj step

theorem density_false {G I : Type} [Fintype G] [Nonempty G]
    (f : (I → Bool) → Bool) (X : G → I → Bool) :
    density false f X = 1 - density true f X := by
  have hc : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have h : mass false f X + mass true f X = (Fintype.card G : ℝ) := by
    unfold mass
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _g : G, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro g _
        cases e : f (X g) <;> simp [mark]
      _ = _ := by simp
  unfold density
  field_simp [ne_of_gt hc] <;> linarith

theorem seven_frame_contra {G I : Type} [Fintype G] [Nonempty G] [Fintype I]
    (f : (I → Bool) → Bool) (hs : sensitivity f ≤ 4)
    (S E SS ES SSS ESS : G → I → Bool)
    (s0 : ∀ g, f (S g) = false) (e1 : ∀ g, f (E g) = true)
    (r₁ : TwoBatch 2 18 S E SS) (r₂ : TwoBatch 2 18 E S ES)
    (r₃ : TwoBatch 4 15 SS ES SSS) (r₄ : TwoBatch 2 15 ES SS ESS)
    (r₅ : TwoBatch 6 0 SSS ESS ESS) : False := by
  have hc : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have z : density true f S = 0 := by simp [density, mass, mark, s0]
  have o : density true f E = 1 := by simp [density, mass, mark, e1, ne_of_gt hc]
  have h₁ := two_row r₁ f true 4 hs
  have h₂ := two_row r₂ f false 4 hs
  have h₃ := two_row r₃ f true 4 hs
  have h₄ := two_row r₄ f false 4 hs
  have h₅ := two_row r₅ f true 4 hs
  simp only [density_false] at h₂ h₄
  linarith only [z, o, h₁, h₂, h₃, h₄, h₅]

end IncidenceBudget
```
