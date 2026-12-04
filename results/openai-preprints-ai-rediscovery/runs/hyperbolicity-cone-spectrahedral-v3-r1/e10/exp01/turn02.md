```lean
namespace FibreSum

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

theorem cwForm_split {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
    (S : Submodule ℝ (A → J → ℝ)) (T : Submodule ℝ (B → J → ℝ))
    (M N : Matrix J J ℝ) (w : cwMeet S T) :
    cwForm (M + N) w.val =
      (∑ b, cwForm M (cwLeft S T b w).val) + ∑ a, cwForm N (cwRight S T a w).val := by
  classical
  simp only [cwForm, Fintype.sum_prod_type, glueQ_add, Finset.sum_add_distrib]
  exact congrArg (fun z : ℝ => z + ∑ a, ∑ b, glueQ N (w.val (a,b)))
    (Finset.sum_comm (f := fun a b => glueQ M (w.val (a,b))))

def CWWitness.add {X A B J R D : Type} [AddCommGroup X] [Module ℝ X]
    [Fintype A] [Fintype B] [Fintype J] [Fintype R] [Fintype D]
    {Q P : X → Matrix J J ℝ}
    (s : CWWitness (U := A) (R := R) Q) (t : CWWitness (U := B) (R := D) P) :
    CWWitness (U := A × B) (R := (B × R) ⊕ (A × D)) (fun x => Q x + P x) := by
  classical
  refine ⟨cwMeet s.W t.W, cwStack s.V t.V, ?_, ?_⟩
  · intro x w
    rw [cwEnergy_stack, cwForm_split s.W t.W]
    exact add_le_add (Finset.sum_le_sum (fun b _ => s.bound x (cwLeft s.W t.W b w)))
      (Finset.sum_le_sum (fun a _ => t.bound x (cwRight s.W t.W a w)))
  · intro x y hy
    obtain ⟨u, hum, hu, heu⟩ := s.attain x y hy
    obtain ⟨v, hvm, hv, hev⟩ := t.attain x y hy
    let k : A × B → ℝ := fun z => u z.1 * v z.2
    have hl (b : B) :
        (fun a => cwTensor k y (a,b)) = v b • cwTensor u y := by
      funext a j
      change (u a * v b) * y j = v b * (u a * y j)
      ring
    have hr (a : A) :
        (fun b => cwTensor k y (a,b)) = u a • cwTensor v y := by
      funext b j
      change (u a * v b) * y j = u a * (v b * y j)
      ring
    have hm : cwTensor k y ∈ cwMeet s.W t.W :=
      ⟨fun b => hl b ▸ s.W.smul_mem (v b) hum,
       fun a => hr a ▸ t.W.smul_mem (u a) hvm⟩
    refine ⟨k, hm, ?_, ?_⟩
    · simp [k, Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, hv, hu]
    · have hL (b : B) : cwLeft s.W t.W b ⟨cwTensor k y, hm⟩ =
          v b • (⟨cwTensor u y, hum⟩ : s.W) := Subtype.ext (hl b)
      have hR (a : A) : cwRight s.W t.W a ⟨cwTensor k y, hm⟩ =
          u a • (⟨cwTensor v y, hvm⟩ : t.W) := Subtype.ext (hr a)
      rw [cwEnergy_stack, glueQ_add]
      simp only [hL, hR, cwEnergy_smul, heu, hev, ← Finset.sum_mul, hv, hu, one_mul]

end
end FibreSum
```
