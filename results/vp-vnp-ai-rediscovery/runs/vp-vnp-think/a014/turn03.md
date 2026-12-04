```lean
open scoped Pointwise

inductive GradientProductTower {R A : Type} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (B : Submodule R A) : ℕ → Submodule R A → Prop where
  | base : GradientProductTower B 0 B
  | step {m : ℕ} {W : Submodule R A} {a b : A}
      (prev : GradientProductTower B m W) (ha : a ∈ W) (hb : b ∈ W) :
      GradientProductTower B (m + 1) (W ⊔ Submodule.span R ({a * b} : Set A))

namespace ProductGrowth

private theorem overlap_bound {K A : Type} [Field K] [AddCommGroup A] [Module K A]
    (P Q D : Submodule K A) [FiniteDimensional K P] [FiniteDimensional K Q]
    (μ : A →ₗ[K] A) (hDQ : D ≤ Q) (hDP : ∀ x ∈ D, μ x ∈ P) :
    FiniteDimensional K ↥(P ⊔ Q.map μ) ∧
      Module.finrank K ↥(P ⊔ Q.map μ) + Module.finrank K D ≤
        Module.finrank K P + Module.finrank K Q := by
  let g : P × Q →ₗ[K] A :=
    P.subtype.comp (LinearMap.fst K P Q) +
      μ.comp (Q.subtype.comp (LinearMap.snd K P Q))
  have hr : LinearMap.range g = P ⊔ Q.map μ := by
    ext x
    constructor
    · rintro ⟨⟨u, v⟩, rfl⟩
      exact Submodule.mem_sup.mpr ⟨_, u.property, _, ⟨_, v.property, rfl⟩, rfl⟩
    · intro hx
      obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
  let f : D →ₗ[K] P :=
    (μ.comp D.subtype).codRestrict P (fun x => hDP x x.property)
  let j : D →ₗ[K] P × Q := (-f).prod (Submodule.inclusion hDQ)
  let i : D →ₗ[K] LinearMap.ker g := j.codRestrict _ (fun x => by
    change -μ (x : A) + μ (x : A) = 0
    simp)
  have hi : Function.Injective i := by
    intro x y h
    exact Subtype.ext (congrArg (fun t : LinearMap.ker g => (t.val.2 : A)) h)
  refine ⟨by rw [← hr]; infer_instance, ?_⟩
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  have he := g.finrank_range_add_finrank_ker
  have hprod : Module.finrank K (P × Q) = Module.finrank K P + Module.finrank K Q := by
    first | exact Module.finrank_prod K P Q | exact?
  rw [hr, hprod] at he
  omega

private def hull {K A : Type} [Field K] [AddCommGroup A] [Module K A]
    (H : ℕ → Submodule K A) (μ : A →ₗ[K] A) : ℕ → Submodule K A
  | 0 => H 0
  | n + 1 => H (n + 1) ⊔ (hull H μ n).map μ

private theorem le_hull {K A : Type} [Field K] [AddCommGroup A] [Module K A]
    (H : ℕ → Submodule K A) (μ : A →ₗ[K] A) (n : ℕ) : H n ≤ hull H μ n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_sup_left

private theorem hull_succ_dim {K A : Type} [Field K] [AddCommGroup A] [Module K A]
    (H : ℕ → Submodule K A) (μ : A →ₗ[K] A)
    (hfin : ∀ n, FiniteDimensional K (H n)) (hmono : ∀ n, H n ≤ H (n + 1))
    (hμ : ∀ n, ∀ x ∈ H n, μ x ∈ H (n + 2)) (n : ℕ) :
    FiniteDimensional K (hull H μ (n + 1)) ∧
      Module.finrank K (hull H μ (n + 1)) ≤
        Module.finrank K (H (n + 1)) + Module.finrank K (H n) := by
  induction n with
  | zero =>
    letI := hfin 0
    letI := hfin 1
    obtain ⟨hf, hd⟩ := overlap_bound (H 1) (H 0) ⊥ μ bot_le (by
      intro x hx
      have hx' : x = 0 := by simpa using hx
      simp [hx'])
    refine ⟨hf, ?_⟩
    change Module.finrank K ↥(H 1 ⊔ (H 0).map μ) ≤
      Module.finrank K (H 1) + Module.finrank K (H 0)
    omega
  | succ n ih =>
    obtain ⟨hf, hd⟩ := ih
    letI := hf
    letI := hfin (n + 2)
    obtain ⟨hf', hd'⟩ := overlap_bound (H (n + 2)) (hull H μ (n + 1)) (H n) μ
      ((hmono n).trans (le_hull H μ _)) (hμ n)
    change Module.finrank K (hull H μ (n + 2)) + Module.finrank K (H n) ≤
      Module.finrank K (H (n + 2)) + Module.finrank K (hull H μ (n + 1)) at hd'
    refine ⟨hf', ?_⟩
    change Module.finrank K (hull H μ (n + 2)) ≤
      Module.finrank K (H (n + 2)) + Module.finrank K (H (n + 1))
    omega

theorem one_product_hilbert_bound {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (W : Submodule K A) (hone : (1 : A) ∈ W) (a b : A) (ha : a ∈ W) (hb : b ∈ W)
    (hfin : ∀ n : ℕ, FiniteDimensional K ↥(W ^ n)) (n : ℕ) :
    FiniteDimensional K ↥((W ⊔ Submodule.span K ({a * b} : Set A)) ^ n) ∧
      Module.finrank K ↥((W ⊔ Submodule.span K ({a * b} : Set A)) ^ n) ≤
        2 * Module.finrank K ↥(W ^ n) := by
  let H (k : ℕ) : Submodule K A := W ^ k
  let U := W ⊔ Submodule.span K ({a * b} : Set A)
  let μ : A →ₗ[K] A :=
    { toFun := fun x => (a * b) * x
      map_add' := mul_add _
      map_smul' := fun c x => by simp [Algebra.smul_def, mul_left_comm] }
  have hμ (x : A) : μ x = (a * b) * x := rfl
  let E := hull H μ
  have hWE (k : ℕ) : W ^ k ≤ E k := le_hull H μ k
  have shift (k : ℕ) {x : A} (hx : x ∈ E k) : μ x ∈ E (k + 1) :=
    (show (E k).map μ ≤ E (k + 1) from le_sup_right) ⟨_, hx, rfl⟩
  have hm (k : ℕ) : H k ≤ H (k + 1) := by
    intro x hx
    change x ∈ W ^ (k + 1)
    rw [pow_succ]
    simpa only [mul_one] using Submodule.mul_mem_mul hx hone
  have hmμ (k : ℕ) (x : A) (hx : x ∈ H k) : μ x ∈ H (k + 2) := by
    change (a * b) * x ∈ W ^ (k + 2)
    rw [pow_succ, pow_succ]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      Submodule.mul_mem_mul (Submodule.mul_mem_mul hx ha) hb
  have rightW : ∀ k : ℕ, ∀ {x y : A}, x ∈ E k → y ∈ W → x * y ∈ E (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro x y hx hy
      apply hWE 1
      rw [show (1 : ℕ) = 0 + 1 by rfl, pow_succ]
      exact Submodule.mul_mem_mul (show x ∈ W ^ 0 from hx) hy
    | succ k ih =>
      intro x y hx hy
      change x ∈ H (k + 1) ⊔ (E k).map μ at hx
      obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
      rw [add_mul]
      apply (E _).add_mem
      · apply hWE
        rw [pow_succ]
        exact Submodule.mul_mem_mul hu hy
      · simpa only [hμ, mul_assoc] using shift (k + 1) (ih hv hy)
  have cover : ∀ k : ℕ, U ^ k ≤ E k := by
    intro k
    induction k with
    | zero => simp [E, hull, H]
    | succ k ih =>
      rw [pow_succ]
      apply Submodule.mul_le.mpr
      intro x hx y hy
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [mul_add]
      apply (E _).add_mem (rightW k (ih hx) hu)
      simpa only [hμ, Algebra.smul_def, mul_assoc, mul_left_comm, mul_comm] using
        (E (k + 1)).smul_mem c (shift k (ih hx))
  have dims (k : ℕ) : FiniteDimensional K (E k) ∧
      Module.finrank K (E k) ≤ 2 * Module.finrank K (H k) := by
    cases k with
    | zero => exact ⟨hfin 0, by change Module.finrank K (H 0) ≤ _; omega⟩
    | succ k =>
      obtain ⟨hf, hd⟩ := hull_succ_dim H μ hfin hm hmμ k
      letI := hfin (k + 1)
      have hi : Function.Injective (Submodule.inclusion (hm k)) := by
        intro x y h
        exact Subtype.ext (congrArg (fun z : H (k + 1) => (z : A)) h)
      have hle := LinearMap.finrank_le_finrank_of_injective hi
      refine ⟨hf, ?_⟩
      change Module.finrank K (hull H μ (k + 1)) ≤ 2 * Module.finrank K (H (k + 1))
      omega
  obtain ⟨hf, hd⟩ := dims n
  letI := hf
  let i := Submodule.inclusion (cover n)
  have hi : Function.Injective i := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : E n => (z : A)) h)
  exact ⟨FiniteDimensional.of_injective i hi,
    (LinearMap.finrank_le_finrank_of_injective hi).trans hd⟩

theorem tower_hilbert_bound {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {B W : Submodule K A} {q : ℕ} (h : GradientProductTower B q W)
    (h1 : (1 : A) ∈ B) (hf : ∀ t : ℕ, FiniteDimensional K ↥(B ^ t)) :
    B ≤ W ∧ ∀ t : ℕ, FiniteDimensional K ↥(W ^ t) ∧
      Module.finrank K ↥(W ^ t) ≤ 2 ^ q * Module.finrank K ↥(B ^ t) := by
  induction h with
  | base => exact ⟨le_rfl, fun t => ⟨hf t, by simp⟩⟩
  | @step m W a b prev ha hb ih =>
    obtain ⟨hBW, hp⟩ := ih
    refine ⟨hBW.trans le_sup_left, fun t => ?_⟩
    obtain ⟨hf', he⟩ := one_product_hilbert_bound W (hBW h1) a b ha hb
      (fun j => (hp j).1) t
    refine ⟨hf', he.trans ?_⟩
    calc
      _ ≤ 2 * (2 ^ m * Module.finrank K ↥(B ^ t)) :=
        Nat.mul_le_mul_left 2 (hp t).2
      _ = _ := by rw [pow_succ]; ring

private theorem exponential_wins (M N : ℕ) : ∃ k : ℕ, (k * M + 1) ^ N < 2 ^ k := by
  have lin (u : ℕ) : u + 1 ≤ 2 ^ u := by
    induction u with
    | zero => decide
    | succ u ih => rw [pow_succ]; omega
  let u := M + N + 2
  let b := u + u + 4
  have hM : M + 1 ≤ 2 ^ u := (show M + 1 ≤ u + 1 by dsimp [u]; omega).trans (lin u)
  have hN : N ≤ u := by dsimp [u]; omega
  have hbase : 2 ^ b * M + 1 ≤ 2 ^ (b + u) := by
    rw [pow_add]
    calc
      _ ≤ 2 ^ b * (M + 1) := by rw [Nat.mul_add, Nat.mul_one]; have := lin b; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hM
  have hexp : (b + u) * N < 2 ^ b := by
    calc
      _ ≤ (b + u) * u := Nat.mul_le_mul_left _ hN
      _ < ((u + 1) * (u + 1)) * 16 := by dsimp only [b]; nlinarith
      _ ≤ (2 ^ u * 2 ^ u) * 16 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (lin u) (lin u))
      _ = _ := by simp only [b, pow_add]; ring
  refine ⟨2 ^ b, ?_⟩
  calc
    _ ≤ (2 ^ (b + u)) ^ N := Nat.pow_le_pow_left hbase _
    _ = 2 ^ ((b + u) * N) := (pow_mul _ _ _).symm
    _ < 2 ^ (2 ^ b) := by
      first | exact Nat.pow_lt_pow_right (by decide) hexp | exact pow_lt_pow_right₀ (by decide) hexp

/-- A fixed filtration shift cannot hide a constant-factor increase in multiplicity
at every degree of a nonzero polynomially bounded dimension profile. -/
theorem multiplicity_le_of_shifted_profile (g : ℕ → ℕ) (B D L N : ℕ)
    (hB : 0 < B) (h0 : 1 ≤ g 0) (hup : ∀ t, g t ≤ (t + 1) ^ N)
    (hshift : ∀ t, D * g t ≤ B * g (t + L)) : D ≤ B := by
  by_contra! hDB
  have step (t : ℕ) : (B + 1) * g t ≤ B * g (t + L) :=
    (Nat.mul_le_mul_right _ (show B + 1 ≤ D from hDB)).trans (hshift t)
  have cancel {x y : ℕ} (h : B * x ≤ B * y) : x ≤ y := by
    by_contra! hc
    have h' := Nat.mul_le_mul_left B (show y + 1 ≤ x from hc)
    nlinarith
  have climb (t k : ℕ) : B * g t + k * g t ≤ B * g (t + k * L) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hi := cancel (show B * g t ≤ B * g (t + k * L) by omega)
      have hs := step (t + k * L)
      rw [show t + (k + 1) * L = t + k * L + L by ring]
      nlinarith only [hi, ih, hs]
  have dbl (t : ℕ) : 2 * g t ≤ g (t + B * L) := by
    apply cancel
    nlinarith only [climb t B]
  have grow (j : ℕ) : 2 ^ j ≤ g (j * (B * L)) := by
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      rw [pow_succ, Nat.succ_mul]
      have h := dbl (j * (B * L))
      omega
  obtain ⟨j, hj⟩ := exponential_wins (B * L) N
  exact (Nat.not_lt_of_ge ((grow j).trans (hup _))) hj

theorem tower_multiplicity_bound {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {B W : Submodule K A} {q D L N : ℕ} (h : GradientProductTower B q W)
    (h1 : (1 : A) ∈ B) (hf : ∀ t : ℕ, FiniteDimensional K ↥(B ^ t))
    (h0 : 1 ≤ Module.finrank K ↥(B ^ (0 : ℕ)))
    (hpoly : ∀ t : ℕ, Module.finrank K ↥(B ^ t) ≤ (t + 1) ^ N)
    (hcopies : ∀ t : ℕ, D * Module.finrank K ↥(B ^ t) ≤
      Module.finrank K ↥(W ^ (t + L))) : D ≤ 2 ^ q := by
  apply multiplicity_le_of_shifted_profile (fun t : ℕ => Module.finrank K ↥(B ^ t))
    (2 ^ q) D L N (by positivity) h0 hpoly
  intro t
  exact (hcopies t).trans (((tower_hilbert_bound h h1 hf).2 (t + L)).2)

end ProductGrowth
```
