```lean
namespace SpanLift

variable {F E V : Type} [Field F] [Field E] [Algebra F E]

local notation "A" => MvPolynomial V F

noncomputable def scale {K : Type} [Field K] (p : MvPolynomial V K) :
    Polynomial (MvPolynomial V K) :=
  aeval (fun v => Polynomial.C (X v : MvPolynomial V K) * Polynomial.X) p

theorem scale_C {K : Type} [Field K] (a : K) :
    scale (C a : MvPolynomial V K) = Polynomial.C (C a) := by
  simp [scale, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]

theorem scale_X {K : Type} [Field K] (v : V) :
    scale (X v : MvPolynomial V K) = Polynomial.C (X v) * Polynomial.X := by
  simp [scale]

theorem scale_add {K : Type} [Field K] (p q : MvPolynomial V K) :
    scale (p + q) = scale p + scale q := by simp [scale]

theorem scale_mul {K : Type} [Field K] (p q : MvPolynomial V K) :
    scale (p * q) = scale p * scale q := by simp [scale]

theorem scale_zero {K : Type} [Field K] (p : MvPolynomial V K) :
    (scale p).coeff 0 = C (constantCoeff p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [scale_C]
  | add p q hp hq => simp [scale_add, hp, hq]
  | mul_X p v _ => simp [scale_mul, scale_X]

inductive Gate (V : Type) (i : ℕ) where
  | var (v : V)
  | scalar
  | plus (j h : Fin i)
  | times (j h : Fin i)

def Valid (l : ℕ → MvPolynomial V E) (i : ℕ) : Gate V i → Prop
  | .var v => l i = X v
  | .scalar => ∃ c : E, l i = C c
  | .plus j h => l i = l j + l h
  | .times j h => l i = l j * l h

theorem choose_gates {l : ℕ → MvPolynomial V E} {s : ℕ}
    (hl : ∀ k < s, (∃ v : V, l k = X v) ∨ (∃ a : E, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) :
    ∃ G : ∀ i, Gate V i, ∀ i < s, Valid l i (G i) := by
  classical
  have H (i : ℕ) : ∃ g : Gate V i, i < s → Valid l i g := by
    by_cases hi : i < s
    · rcases hl i hi with ⟨v, h⟩ | ⟨c, h⟩ | ⟨j, hj, k, hk, h⟩ | ⟨j, hj, k, hk, h⟩
      · exact ⟨.var v, fun _ => h⟩
      · exact ⟨.scalar, fun _ => ⟨c, h⟩⟩
      · exact ⟨.plus ⟨j, hj⟩ ⟨k, hk⟩, fun _ => h⟩
      · exact ⟨.times ⟨j, hj⟩ ⟨k, hk⟩, fun _ => h⟩
    · exact ⟨.scalar, fun h => (hi h).elim⟩
  exact ⟨fun i => (H i).choose, fun i => (H i).choose_spec⟩

noncomputable def affine (a b : F) : Polynomial A :=
  Polynomial.C (C a) + Polynomial.C (C b) * Polynomial.X

noncomputable def next {i : ℕ} (a b : F) (g : Gate V i)
    (u : Fin i → ℕ → Polynomial A) : ℕ → Polynomial A
  | 0 => affine a b
  | n+1 =>
    match g with
    | .var v => if n = 0 then Polynomial.C (X v) else 0
    | .scalar => 0
    | .plus j h => u j (n+1) + u h (n+1)
    | .times j h => ∑ ab ∈ Finset.antidiagonal (n+1), u j ab.1 * u h ab.2

noncomputable def liftRows (a b : ℕ → F) (G : ∀ i, Gate V i)
    (i : ℕ) : ℕ → Polynomial A :=
  next (a i) (b i) (G i) (fun j => liftRows a b G j.val)
termination_by i
decreasing_by exact j.isLt

noncomputable def spec (α : E) : Polynomial A →+* MvPolynomial V E :=
  Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap F E)) (C α)

theorem spec_affine (α : E) (a b : F) :
    spec (V := V) α (affine a b) = C (algebraMap F E a + algebraMap F E b * α) := by
  simp [spec, affine, Polynomial.eval₂_add, Polynomial.eval₂_mul]

theorem liftRows_correct (α : E) (a b : ℕ → F) (G : ∀ i, Gate V i)
    (l : ℕ → MvPolynomial V E) (s : ℕ)
    (hv : ∀ i < s, Valid l i (G i))
    (hc : ∀ i < s, constantCoeff (l i) = algebraMap F E (a i) + algebraMap F E (b i) * α)
    (i : ℕ) (hi : i < s) (k : ℕ) :
    spec α (liftRows a b G i k) = (scale (l i)).coeff k := by
  induction i using Nat.strong_induction_on generalizing k with
  | h i ih =>
    rw [liftRows]
    cases k with
    | zero => rw [next, spec_affine, scale_zero, hc i hi]
    | succ n =>
      have hg := hv i hi
      cases he : G i with
      | var v =>
        rw [he] at hg
        change l i = X v at hg
        rw [hg, scale_X]
        cases n <;> simp [next, he, spec, Polynomial.coeff_mul_X, Polynomial.coeff_C]
      | scalar =>
        rw [he] at hg
        obtain ⟨c, hc'⟩ := hg
        rw [hc', scale_C]
        simp [next, he, Polynomial.coeff_C]
      | plus j h =>
        rw [he] at hg
        change l i = l j + l h at hg
        simp [next, he, hg, scale_add, ih j j.isLt (j.isLt.trans hi),
          ih h h.isLt (h.isLt.trans hi)]
      | times j h =>
        rw [he] at hg
        change l i = l j * l h at hg
        simp [next, he, hg, scale_mul, Polynomial.coeff_mul,
          ih j j.isLt (j.isLt.trans hi), ih h h.isLt (h.isLt.trans hi)]

theorem degree_sum {ι : Type} (t : Finset ι) (f : ι → Polynomial A) (D : ℕ)
    (h : ∀ x ∈ t, (f x).natDegree ≤ D) : (∑ x ∈ t, f x).natDegree ≤ D := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.sum_insert hx]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      (h x (Finset.mem_insert_self _ _))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy)))

theorem affine_degree (a b : F) : (affine (V := V) a b).natDegree ≤ 1 := by
  unfold affine
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · simp
  · exact (Polynomial.natDegree_mul_le.trans (by simp))

theorem liftRows_degree (a b : ℕ → F) (G : ∀ i, Gate V i) (i k : ℕ) :
    (liftRows a b G i k).natDegree ≤ (i+1)*k+1 := by
  induction i using Nat.strong_induction_on generalizing k with
  | h i ih =>
    rw [liftRows]
    cases k with
    | zero => simpa [next] using affine_degree (V := V) (a i) (b i)
    | succ n =>
      have hp (j : Fin i) (k : ℕ) :
          (liftRows a b G j k).natDegree ≤ i*k+1 := by
        apply (ih j j.isLt k).trans
        exact Nat.add_le_add_right (Nat.mul_le_mul_right k j.isLt) 1
      cases he : G i with
      | var v => cases n <;> simp [next, he]
      | scalar => simp [next, he]
      | plus j h =>
        simp only [next, he]
        apply (Polynomial.natDegree_add_le _ _).trans
        apply (max_le (hp j _) (hp h _)).trans
        gcongr
        omega
      | times j h =>
        simp only [next, he]
        apply degree_sum
        intro ab hab
        have hab' : ab.1 + ab.2 = n+1 := Finset.mem_antidiagonal.mp hab
        apply Polynomial.natDegree_mul_le.trans
        apply (Nat.add_le_add (hp j _) (hp h _)).trans
        calc
          _ = i * (ab.1 + ab.2) + 2 := by ring
          _ ≤ (i+1)*(n+1)+1 := by rw [hab']; nlinarith

theorem retract_exists : ∃ φ : E →ₗ[F] F, φ 1 = 1 := by
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F E)
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective F E))
  exact ⟨φ, by simpa using LinearMap.congr_fun hφ 1⟩

theorem reconstruct {ι : Type} (I : Finset ι) (w : ι → E)
    (q : ι → A) (f : A)
    (φ : E →ₗ[F] F) (hφ : φ 1 = 1)
    (he : MvPolynomial.map (algebraMap F E) f =
      ∑ i ∈ I, C (w i) * MvPolynomial.map (algebraMap F E) (q i)) :
    f = ∑ i ∈ I, C (φ (w i)) * q i := by
  classical
  ext d
  have h := congrArg (fun p : MvPolynomial V E => φ (p.coeff d)) he
  have hr (a : F) (b : E) : φ (b * algebraMap F E a) = a * φ b := by
    rw [mul_comm, ← Algebra.smul_def, φ.map_smul]
    rfl
  have h1 (a : F) : φ (algebraMap F E a) = a := by
    simpa [hφ] using hr a 1
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    h1, map_sum, hr] at h ⊢
  simpa only [mul_comm] using h

end SpanLift
```
