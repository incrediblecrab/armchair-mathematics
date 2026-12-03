```lean
namespace SignedMask

structure Law {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Type*) [Fintype Ω] (f : Cube ι → ℝ) where
  wt : Ω → ℝ
  mask : Ω → Finset ι
  spin : Ω → ι → ℝ
  nonneg : ∀ a, 0 ≤ wt a
  mass : (∑ a, wt a) = 1
  supported : ∀ a, fourierCoeff f (mask a) ≠ 0
  square : ∀ a i, spin a i ^ 2 = if i ∈ mask a then 1 else 0
  mean : ∀ i, (∑ a, wt a * spin a i) = fourierCoeff f {i}
  cross : ∀ i j, i ≠ j → (∑ a, wt a * (spin a i * spin a j)) = 0

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {f : Cube ι → ℝ}

noncomputable def Law.incl (L : Law Ω f) (i : ι) : ℝ :=
  ∑ a, if i ∈ L.mask a then L.wt a else 0

theorem Law.gram (L : Law Ω f) (i j : ι) :
    (∑ a, L.wt a * (L.spin a i * L.spin a j)) =
      if i = j then L.incl i else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos (rfl : i = i)]
    simp only [← pow_two, L.square, mul_ite, mul_one, mul_zero, Law.incl]
  · simpa only [if_neg h] using L.cross i j h

theorem Law.projected (L : Law Ω f) (r : ι → ℝ) :
    (∑ i, fourierCoeff f {i} * r i)^2 ≤ ∑ i, L.incl i * r i^2 := by
  classical
  let Y (a : Ω) := ∑ i, L.spin a i * r i
  let m := ∑ i, fourierCoeff f {i} * r i
  have first : ∑ a, L.wt a * Y a = m := by
    calc
      _ = ∑ a, ∑ i, (L.wt a * L.spin a i) * r i := by
        simp only [Y, Finset.mul_sum, mul_assoc]
      _ = ∑ i, (∑ a, L.wt a * L.spin a i) * r i := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ = m := by simp only [L.mean, m]
  have corr (j : ι) : ∑ a, (L.wt a * Y a) * L.spin a j = L.incl j * r j := by
    calc
      _ = ∑ a, ∑ i, (L.wt a * (L.spin a i * L.spin a j)) * r i := by
        apply Finset.sum_congr rfl
        intro a _
        simp only [Y, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, (∑ a, L.wt a * (L.spin a i * L.spin a j)) * r i := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ = _ := by simp [L.gram, ite_mul]
  have second : ∑ a, L.wt a * Y a ^ 2 = ∑ i, L.incl i * r i ^ 2 := by
    calc
      _ = ∑ a, ∑ i, (L.wt a * Y a * L.spin a i) * r i := by
        apply Finset.sum_congr rfl
        intro a _
        rw [pow_two, ← mul_assoc]
        change (L.wt a * Y a) * (∑ i, L.spin a i * r i) = _
        rw [Finset.mul_sum]
        simp only [mul_assoc]
      _ = ∑ i, (∑ a, (L.wt a * Y a) * L.spin a i) * r i := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ = _ := by simp only [corr]; simp only [pow_two, mul_assoc]
  have h : 0 ≤ ∑ a, L.wt a * (Y a - m)^2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (L.nonneg a) (sq_nonneg _)
  have ex (a : Ω) : L.wt a * (Y a - m)^2 =
      (L.wt a * Y a^2 - (2*m) * (L.wt a * Y a)) + m^2 * L.wt a := by ring
  simp only [ex, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, L.mass, mul_one, first, second] at h
  change m^2 ≤ _
  linarith

noncomputable def Law.toMix (L : Law Ω f) : FourierSupportMix f := by
  classical
  let p (s : Finset ι) := ∑ a, if L.mask a = s then L.wt a else 0
  let t (i : ι) := fourierCoeff f {i} / L.incl i
  have single (i : ι) : fourierCoeff f {i} = L.incl i * t i := by
    by_cases hz : L.incl i = 0
    · have h : (fourierCoeff f {i})^2 ≤ L.incl i := by
        simpa [ite_pow, mul_ite] using L.projected (fun j => if j = i then 1 else 0)
      rw [hz] at h ⊢
      rw [zero_mul]
      nlinarith
    · dsimp [t]
      field_simp
  refine ⟨p, L.incl, t, ?_, ?_, ?_, ?_, single, ?_⟩
  · intro s
    exact Finset.sum_nonneg fun a _ => by split_ifs <;> first | exact L.nonneg a | rfl
  · dsimp [p]
    rw [Finset.sum_comm]
    simpa using L.mass
  · intro s hs hc
    apply hs
    have H (a : Ω) : L.mask a ≠ s := fun he => L.supported a (he ▸ hc)
    simp [p, H]
  · intro i
    symm
    calc
      _ = ∑ s : Finset ι, ∑ a, if L.mask a = s then
              (if i ∈ s then L.wt a else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases hi : i ∈ s <;> simp [p, hi]
      _ = L.incl i := by rw [Finset.sum_comm]; simp [Law.incl]
  · let E := ∑ i, L.incl i * t i ^ 2
    have he : (∑ i, fourierCoeff f {i} * t i) = E := by
      apply Finset.sum_congr rfl
      intro i _
      rw [single i, pow_two, mul_assoc]
    have h := L.projected t
    rw [he] at h
    change E ^ 2 ≤ E at h
    change E ≤ 1
    nlinarith only [h, sq_nonneg (E-1)]

theorem sufficient
    (h : ∀ n (g : Cube (Fin n) → ℝ), IsBoolean g →
      ∃ k : ℕ, Nonempty (Law (Fin k) g)) : P := by
  refine ⟨1, ?_⟩
  intro n g hg
  obtain ⟨k, ⟨L⟩⟩ := h n g hg
  simpa only [one_mul] using supportMix_singletonSum_le_sqrt_degree L.toMix

namespace Six

def sg (b : Bool) : ℤ := if b then -1 else 1

@[simp] theorem cast_sg (b : Bool) : (sg b : ℝ) = sign b := by
  cases b <;> norm_num [sg, sign]

def idx (x : Cube (Fin 6)) : ℕ := ∑ i : Fin 6, if x i then 2^i.val else 0

def truth (x : Cube (Fin 6)) : ℤ :=
  sg ((0xe0ecea7f01a8c8f8 : ℕ).testBit (idx x))

noncomputable def gate (x : Cube (Fin 6)) : ℝ := truth x

theorem gate_boolean : IsBoolean gate := by
  intro x
  cases h : (0xe0ecea7f01a8c8f8 : ℕ).testBit (idx x) <;>
    simp [gate, truth, h, sg]

def num (s : Finset (Fin 6)) : ℤ :=
  ∑ x : Cube (Fin 6), truth x * ∏ i ∈ s, sg (x i)

theorem coeff_num (s : Finset (Fin 6)) :
    fourierCoeff gate s = (64 : ℝ)⁻¹ * (num s : ℝ) := by
  classical
  have hc : Fintype.card (Cube (Fin 6)) = 64 := by norm_num [Cube, Fintype.card_pi]
  have hcard (F : Fintype (Cube (Fin 6))) : @Fintype.card _ F = 64 :=
    (congrArg (fun G : Fintype (Cube (Fin 6)) => @Fintype.card _ G)
      (Subsingleton.elim _ _)).trans hc
  simp only [fourierCoeff, average, hcard, Nat.cast_ofNat, num, gate, character,
    Int.cast_sum, Int.cast_mul, Int.cast_prod, cast_sg]
  <;> congr 1
  <;> exact Finset.sum_congr (Finset.ext fun _ => by simp) (fun _ _ => rfl)

def code (j : Fin 4) : ℕ := ![7, 25, 44, 50] j

def mask (j : Fin 4) : Finset (Fin 6) :=
  Finset.univ.filter (fun i : Fin 6 => (code j).testBit i.val)

def align (i : Fin 6) : ℤ := if i = 3 ∨ i = 4 then -1 else 1

abbrev Atom := Fin 4 × Fin 4

def spinZ (a : Atom) (i : Fin 6) : ℤ :=
  if i ∈ mask a.1 then
    if ((mask a.1).filter (fun k => k < i)).card = a.2.val then -align i else align i
  else 0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem gate_data :
    (∀ j : Fin 4, num (mask j) ≠ 0) ∧
    (∀ i : Fin 6, num {i} = 16 * align i) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem atom_data :
    (∀ a i, spinZ a i ^ 2 = if i ∈ mask a.1 then 1 else 0) ∧
    (∀ i, (∑ a : Atom, spinZ a i) = 4 * align i) ∧
    (∀ i j, i ≠ j → (∑ a : Atom, spinZ a i * spinZ a j) = 0) := by decide +kernel

noncomputable def law : Law Atom gate where
  wt := fun _ => (16 : ℝ)⁻¹
  mask := fun a => mask a.1
  spin := fun a i => (spinZ a i : ℝ)
  nonneg := fun _ => by norm_num
  mass := by norm_num [Atom, Fintype.card_prod]
  supported := by
    intro a
    rw [coeff_num]
    apply mul_ne_zero (by norm_num)
    exact_mod_cast gate_data.1 a.1
  square := by
    intro a i
    by_cases h : i ∈ mask a.1 <;>
      simpa [h] using congrArg (fun z : ℤ => (z : ℝ)) (atom_data.1 a i)
  mean := by
    intro i
    rw [← Finset.mul_sum, ← Int.cast_sum, atom_data.2.1, coeff_num, gate_data.2]
    push_cast
    ring
  cross := by
    intro i j h
    simp only [← Int.cast_mul, ← Finset.mul_sum, ← Int.cast_sum,
      atom_data.2.2 i j h, Int.cast_zero, mul_zero]

theorem weighted (r : Fin 6 → ℝ) (D : ℝ)
    (h : ∀ s, fourierCoeff gate s ≠ 0 → (∑ i ∈ s, r i^2) ≤ D) :
    (∑ i, fourierCoeff gate {i} * r i)^2 ≤ D :=
  supportMix_weighted_bound law.toMix r D h

end Six
end SignedMask
```
