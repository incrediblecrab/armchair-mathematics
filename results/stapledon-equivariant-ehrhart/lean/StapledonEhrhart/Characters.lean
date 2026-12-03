import StapledonEhrhart.Statement

/-!
# Characters of S₃ × C₅

Explicit integer matrix representations: the trivial, sign and standard (on ℤ³/ℤ(1,1,1))
representations of S₃, and the trivial and reduced regular (on ℤ[C₅]/ℤ·Σg, character Ψ = sum of
the four nontrivial characters) representations of C₅, combined by Kronecker products. Their
characters are `chiS3 a ⊠ chiC5 b`, and every ℕ-combination of them is a character
(`isCharacter_comb`).
-/

namespace Stapledon122

open Equiv Matrix

section General
variable {H : Type} [Group H]

theorem isCharacter_zero : IsCharacter (fun _ : H => (0 : ℂ)) := by
  let r : Representation ℂ H (Fin 0 → ℂ) := 1
  refine ⟨Fin 0 → ℂ, inferInstance, inferInstance, inferInstance, r, ?_⟩
  intro h
  have hr : r h = 0 := by
    apply LinearMap.ext
    intro x
    funext i
    exact Fin.elim0 i
  rw [hr, map_zero]

theorem isCharacter_add {χ₁ χ₂ : H → ℂ} (h₁ : IsCharacter χ₁) (h₂ : IsCharacter χ₂) :
    IsCharacter (fun h => χ₁ h + χ₂ h) := by
  obtain ⟨W₁, add₁, mod₁, dim₁, r₁, tr₁⟩ := h₁
  obtain ⟨W₂, add₂, mod₂, dim₂, r₂, tr₂⟩ := h₂
  letI := add₁
  letI := mod₁
  letI := dim₁
  letI := add₂
  letI := mod₂
  letI := dim₂
  let r : Representation ℂ H (W₁ × W₂) :=
    { toFun := fun h => (r₁ h).prodMap (r₂ h)
      map_one' := by
        simp only [map_one] <;> exact LinearMap.ext (fun ⟨x, y⟩ => rfl)
      map_mul' := fun g h => by
        simp only [map_mul] <;> exact LinearMap.ext (fun ⟨x, y⟩ => rfl) }
  refine ⟨W₁ × W₂, inferInstance, inferInstance, inferInstance, r, ?_⟩
  intro h
  change LinearMap.trace ℂ (W₁ × W₂) ((r₁ h).prodMap (r₂ h)) = _
  rw [LinearMap.trace_prodMap', tr₁ h, tr₂ h]

theorem isCharacter_nsmul {χ : H → ℂ} (hχ : IsCharacter χ) (n : ℕ) :
    IsCharacter (fun h => (n : ℂ) * χ h) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul] using (isCharacter_zero (H := H))
  | succ n ih =>
    simpa only [Nat.cast_succ, add_mul, one_mul] using (isCharacter_add ih hχ)

theorem isCharacter_of_matrixHom {n : Type} [Fintype n] [DecidableEq n] (ρ : H →* Matrix n n ℤ) :
    IsCharacter (fun h => (((ρ h).trace : ℤ) : ℂ)) := by
  let e : Matrix n n ℂ ≃ₐ[ℂ] Module.End ℂ (n → ℂ) := Matrix.toLinAlgEquiv'
  let r : Representation ℂ H (n → ℂ) :=
    e.toAlgHom.toRingHom.toMonoidHom.comp ((Int.castRingHom ℂ).mapMatrix.toMonoidHom.comp ρ)
  refine ⟨n → ℂ, inferInstance, inferInstance, inferInstance, r, ?_⟩
  intro h
  change LinearMap.trace ℂ (n → ℂ) (((ρ h).map (Int.castRingHom ℂ)).toLin') = _
  rw [Matrix.trace_toLin'_eq]
  change (∑ i : n, (Int.castRingHom ℂ) (ρ h i i)) = (Int.castRingHom ℂ) (∑ i : n, ρ h i i)
  rw [map_sum]

theorem isCharacter_congr {χ χ' : H → ℂ} (hχ : IsCharacter χ) (h : ∀ g, χ g = χ' g) :
    IsCharacter χ' := by
  rwa [← funext h]

end General

/-- The standard representation of S₃ on ℤ³/ℤ(1,1,1), in the basis ē₀, ē₁ (ē₂ = −ē₀ − ē₁). -/
def stdMat (p : Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j =>
  (if p (Fin.castSucc j) = Fin.castSucc i then 1 else 0) - (if p (Fin.castSucc j) = 2 then 1 else 0)

def stdS3 : Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun := stdMat
  map_one' := by decide
  map_mul' := by decide

def sgnS3 : Perm (Fin 3) →* Matrix (Fin 1) (Fin 1) ℤ where
  toFun p := Matrix.of fun _ _ => ((Perm.sign p : ℤˣ) : ℤ)
  map_one' := by decide
  map_mul' := by decide

def trivS3 : Perm (Fin 3) →* Matrix (Fin 1) (Fin 1) ℤ := 1

/-- The reduced regular representation of C₅ on ℤ[C₅]/ℤ·(Σ g), basis ē₀, …, ē₃. -/
def psiMat (z : Multiplicative (ZMod 5)) : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i l =>
  let j : Fin 5 := ⟨(Multiplicative.toAdd z).val, (Multiplicative.toAdd z).val_lt⟩
  (if Fin.castSucc l + j = Fin.castSucc i then 1 else 0) - (if Fin.castSucc l + j = 4 then 1 else 0)

def psiC5 : Multiplicative (ZMod 5) →* Matrix (Fin 4) (Fin 4) ℤ where
  toFun := psiMat
  map_one' := by decide
  map_mul' := by decide

def trivC5 : Multiplicative (ZMod 5) →* Matrix (Fin 1) (Fin 1) ℤ := 1

/-- External tensor product of matrix representations. -/
def kron {H₁ H₂ : Type} [Group H₁] [Group H₂] {m n : Type} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : H₁ →* Matrix m m ℤ) (B : H₂ →* Matrix n n ℤ) :
    H₁ × H₂ →* Matrix (m × n) (m × n) ℤ where
  toFun g := Matrix.kroneckerMap (· * ·) (A g.1) (B g.2)
  map_one' := by
    change Matrix.kroneckerMap (· * ·) (A 1) (B 1) = 1
    simp only [map_one] <;> apply Matrix.one_kronecker_one
  map_mul' g h := by
    change Matrix.kroneckerMap (· * ·) (A (g.1 * h.1)) (B (g.2 * h.2)) = _
    simp only [map_mul]
    rw [Matrix.mul_kronecker_mul]

theorem trace_kron {H₁ H₂ : Type} [Group H₁] [Group H₂] {m n : Type} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (A : H₁ →* Matrix m m ℤ)
    (B : H₂ →* Matrix n n ℤ) (g : H₁ × H₂) :
    (kron A B g).trace = (A g.1).trace * (B g.2).trace := by
  change (Matrix.kroneckerMap (· * ·) (A g.1) (B g.2)).trace = _
  apply Matrix.trace_kronecker

/-- Character values. -/
def chiS3 : Fin 3 → Perm (Fin 3) → ℤ
  | 0 => fun _ => 1
  | 1 => fun p => ((Perm.sign p : ℤˣ) : ℤ)
  | 2 => fun p => (stdMat p).trace

def chiC5 : Fin 2 → Multiplicative (ZMod 5) → ℤ
  | 0 => fun _ => 1
  | 1 => fun z => (psiMat z).trace

theorem isCharacter_block (a : Fin 3) (b : Fin 2) :
    IsCharacter (fun g : G => ((chiS3 a g.1 * chiC5 b g.2 : ℤ) : ℂ)) := by
  have hOne : (1 : Matrix (Fin 1) (Fin 1) ℤ).trace = 1 := by decide
  obtain ⟨d, A, hA⟩ :
      ∃ (d : ℕ) (A : Perm (Fin 3) →* Matrix (Fin d) (Fin d) ℤ),
        ∀ p, (A p).trace = chiS3 a p := by
    fin_cases a
    · exact ⟨1, trivS3, fun _ => hOne⟩
    · refine ⟨1, sgnS3, fun p => ?_⟩
      change (∑ _i : Fin 1, ((Perm.sign p : ℤˣ) : ℤ)) = ((Perm.sign p : ℤˣ) : ℤ)
      rw [Fin.sum_univ_one]
    · exact ⟨2, stdS3, fun _ => rfl⟩
  obtain ⟨e, B, hB⟩ :
      ∃ (e : ℕ) (B : Multiplicative (ZMod 5) →* Matrix (Fin e) (Fin e) ℤ),
        ∀ z, (B z).trace = chiC5 b z := by
    fin_cases b
    · exact ⟨1, trivC5, fun _ => hOne⟩
    · exact ⟨4, psiC5, fun _ => rfl⟩
  refine isCharacter_congr (isCharacter_of_matrixHom (kron A B)) ?_
  intro g
  rw [trace_kron, hA, hB]

/-- A ℕ-combination of the six blocks is a character. -/
theorem isCharacter_comb (n : Fin 3 → Fin 2 → ℕ) :
    IsCharacter (fun g : G => ((∑ a, ∑ b, (n a b : ℤ) * (chiS3 a g.1 * chiC5 b g.2) : ℤ) : ℂ)) := by
  let f (a : Fin 3) (b : Fin 2) (g : G) : ℂ :=
    (n a b : ℂ) * ((chiS3 a g.1 * chiC5 b g.2 : ℤ) : ℂ)
  have hf (a : Fin 3) (b : Fin 2) : IsCharacter (f a b) :=
    isCharacter_nsmul (isCharacter_block a b) (n a b)
  have hr (a : Fin 3) := isCharacter_add (hf a 0) (hf a 1)
  refine isCharacter_congr (isCharacter_add (isCharacter_add (hr 0) (hr 1)) (hr 2)) ?_
  intro g
  simp only [f, Fin.sum_univ_three, Fin.sum_univ_two] <;> push_cast <;> ring

end Stapledon122
