```lean
noncomputable section
open scoped BigOperators

def cwTensor {U J : Type} (u : U → ℝ) (y : J → ℝ) : U → J → ℝ :=
  fun a j => u a * y j

def cwForm {U J : Type} [Fintype U] [Fintype J]
    (Y : Matrix J J ℝ) (w : U → J → ℝ) : ℝ :=
  ∑ a, glueQ Y (w a)

def cwEnergy {X U J R : Type} [AddCommGroup X] [Module ℝ X] [Fintype R]
    {W : Submodule ℝ (U → J → ℝ)}
    (V : R → X →ₗ[ℝ] W →ₗ[ℝ] ℝ) (x : X) (w : W) : ℝ :=
  ∑ r, (V r x w)^2

structure CWWitness {X U J R : Type} [AddCommGroup X] [Module ℝ X]
    [Fintype U] [Fintype J] [Fintype R] (Q : X → Matrix J J ℝ) where
  W : Submodule ℝ (U → J → ℝ)
  V : R → X →ₗ[ℝ] W →ₗ[ℝ] ℝ
  bound : ∀ x (w : W), cwEnergy V x w ≤ cwForm (Q x) w.val
  attain : ∀ x (y : J → ℝ), (∑ j, y j ^ 2) = 1 →
    ∃ (u : U → ℝ) (hm : cwTensor u y ∈ W),
      (∑ a, u a ^ 2) = 1 ∧ cwEnergy V x ⟨cwTensor u y, hm⟩ = glueQ (Q x) y

theorem cwEnergy_smul {X U J R : Type} [AddCommGroup X] [Module ℝ X] [Fintype R]
    {W : Submodule ℝ (U → J → ℝ)}
    (V : R → X →ₗ[ℝ] W →ₗ[ℝ] ℝ) (x : X) (c : ℝ) (w : W) :
    cwEnergy V x (c • w) = c^2 * cwEnergy V x w := by
  simp [cwEnergy, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem cwForm_tensor {U J : Type} [Fintype U] [Fintype J]
    (Y : Matrix J J ℝ) (u : U → ℝ) (y : J → ℝ) :
    cwForm Y (cwTensor u y) = (∑ a, u a^2) * glueQ Y y := by
  unfold cwForm
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [cwTensor, glueQ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def cwMeet {A B J : Type}
    (S : Submodule ℝ (A → J → ℝ)) (T : Submodule ℝ (B → J → ℝ)) :
    Submodule ℝ (A × B → J → ℝ) where
  carrier := {w | (∀ b, (fun a => w (a,b)) ∈ S) ∧ (∀ a, (fun b => w (a,b)) ∈ T)}
  zero_mem' := ⟨fun _ => S.zero_mem, fun _ => T.zero_mem⟩
  add_mem' := fun hv hw =>
    ⟨fun b => S.add_mem (hv.1 b) (hw.1 b), fun a => T.add_mem (hv.2 a) (hw.2 a)⟩
  smul_mem' := fun c _ hv =>
    ⟨fun b => S.smul_mem c (hv.1 b), fun a => T.smul_mem c (hv.2 a)⟩

def cwLeft {A B J : Type}
    (S : Submodule ℝ (A → J → ℝ)) (T : Submodule ℝ (B → J → ℝ)) (b : B) :
    cwMeet S T →ₗ[ℝ] S where
  toFun w := ⟨fun a => w.val (a,b), w.property.1 b⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cwRight {A B J : Type}
    (S : Submodule ℝ (A → J → ℝ)) (T : Submodule ℝ (B → J → ℝ)) (a : A) :
    cwMeet S T →ₗ[ℝ] T where
  toFun w := ⟨fun b => w.val (a,b), w.property.2 a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cwPull {X E F : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (v : X →ₗ[ℝ] E →ₗ[ℝ] ℝ) (g : F →ₗ[ℝ] E) : X →ₗ[ℝ] F →ₗ[ℝ] ℝ where
  toFun x := (v x).comp g
  map_add' x y := by ext w; simp
  map_smul' c x := by ext w; simp

def cwStack {X A B J R D : Type} [AddCommGroup X] [Module ℝ X]
    {S : Submodule ℝ (A → J → ℝ)} {T : Submodule ℝ (B → J → ℝ)}
    (V : R → X →ₗ[ℝ] S →ₗ[ℝ] ℝ) (L : D → X →ₗ[ℝ] T →ₗ[ℝ] ℝ) :
    (B × R) ⊕ (A × D) → X →ₗ[ℝ] cwMeet S T →ₗ[ℝ] ℝ
  | .inl (b,r) => cwPull (V r) (cwLeft S T b)
  | .inr (a,d) => cwPull (L d) (cwRight S T a)

theorem cwEnergy_stack {X A B J R D : Type} [AddCommGroup X] [Module ℝ X]
    [Fintype A] [Fintype B] [Fintype R] [Fintype D]
    {S : Submodule ℝ (A → J → ℝ)} {T : Submodule ℝ (B → J → ℝ)}
    (V : R → X →ₗ[ℝ] S →ₗ[ℝ] ℝ) (L : D → X →ₗ[ℝ] T →ₗ[ℝ] ℝ)
    (x : X) (w : cwMeet S T) :
    cwEnergy (cwStack V L) x w =
      (∑ b, cwEnergy V x (cwLeft S T b w)) + ∑ a, cwEnergy L x (cwRight S T a w) := by
  classical
  simp [cwEnergy, Fintype.sum_sum_type, Fintype.sum_prod_type, cwStack, cwPull]

end
```
