```lean
theorem pencil_intermediate_iff
    {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : X →L[ℂ] X) (T : H →L[ℂ] H) (E : X →L[ℂ] H) (i : H →L[ℂ] X)
    (hi : ∀ h, E (i h) = h) (hE : ∀ x, E (S x) = T (E x)) :
    (∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M) ↔
    (∃ L : Submodule ℂ X, IsClosed (L : Set X) ∧ E.toLinearMap.ker < L ∧ L ≠ ⊤ ∧
      ∀ x ∈ L, S x ∈ L) := by
  constructor
  · rintro ⟨M, hc, hb, ht, hM⟩
    let L := M.comap E.toLinearMap
    have hk : E.toLinearMap.ker ≤ L := by
      intro x hx
      change E x = 0 at hx
      change E x ∈ M
      rw [hx]
      exact M.zero_mem
    refine ⟨L, hc.preimage E.continuous, (lt_iff_le_not_ge).2 ⟨hk, ?_⟩, ?_, ?_⟩
    · intro hle
      apply hb
      apply bot_unique
      intro m hm
      have hmi : i m ∈ L := by
        change E (i m) ∈ M
        rwa [hi]
      have hz := hle hmi
      change E (i m) = 0 at hz
      change m = 0
      simpa only [hi] using hz
    · intro h
      apply ht
      apply top_unique
      intro m _
      have hm : i m ∈ L := by simp [h]
      change E (i m) ∈ M at hm
      simpa only [hi] using hm
    · intro x hx
      change E (S x) ∈ M
      rw [hE]
      exact hM _ hx
  · rintro ⟨L, hc, hk, ht, hL⟩
    let M := L.comap i.toLinearMap
    have hd (x : X) : x - i (E x) ∈ L := by
      apply hk.le
      change E (x - i (E x)) = 0
      rw [map_sub, hi, sub_self]
    have lift_mem (x : X) : E x ∈ M ↔ x ∈ L := by
      change i (E x) ∈ L ↔ x ∈ L
      constructor
      · intro hm
        simpa using L.add_mem (hd x) hm
      · intro hx
        simpa using L.sub_mem hx (hd x)
    refine ⟨M, hc.preimage i.continuous, ?_, ?_, ?_⟩
    · intro hb
      apply hk.not_ge
      intro x hx
      have hm := (lift_mem x).2 hx
      rw [hb] at hm
      change E x = 0
      simpa only [Submodule.mem_bot] using hm
    · intro h
      apply ht
      apply top_unique
      intro x _
      exact (lift_mem x).1 (by simp [h])
    · intro x hx
      rw [← hi x, ← hE]
      exact (lift_mem _).2 (hL _ hx)

namespace PencilBlocks

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

def Lower (A : X →L[ℂ] X) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ x, ‖x‖ ≤ k * ‖A x‖

theorem shift_sub_strict (S L A : X →L[ℂ] X)
    (hLS : ∀ x, L (S x) = x) (hL : ∀ x, ‖L x‖ ≤ ‖x‖)
    (hc : ∃ c : X, c ≠ 0 ∧ L c = 0) (hA : ‖A‖ < 1) :
    Lower (S - A) ∧ ¬ Function.Surjective (S - A) := by
  have hd : 0 < 1 - ‖A‖ := sub_pos.mpr hA
  constructor
  · refine ⟨(1 - ‖A‖)⁻¹, inv_pos.mpr hd, fun x => ?_⟩
    have he : ‖x‖ ≤ ‖(S - A) x‖ + ‖A‖ * ‖x‖ := calc
      ‖x‖ = ‖L (S x)‖ := by rw [hLS]
      _ ≤ ‖S x‖ := hL _
      _ = ‖(S x - A x) + A x‖ := by rw [sub_add_cancel]
      _ ≤ ‖S x - A x‖ + ‖A x‖ := norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl (A.le_opNorm x)
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hd).mpr
    linarith
  · intro hs
    obtain ⟨c, hc0, hcL⟩ := hc
    obtain ⟨x, hx⟩ := hs c
    have hh := congrArg L hx
    change L (S x - A x) = L c at hh
    rw [map_sub, hLS, hcL, sub_eq_zero] at hh
    have hsmall : ‖x‖ ≤ ‖A‖ * ‖x‖ := calc
      ‖x‖ = ‖L (A x)‖ := congrArg norm hh
      _ ≤ _ := (hL _).trans (A.le_opNorm x)
    have hx0 : x = 0 := by
      by_contra hn
      linarith [mul_lt_mul_of_pos_right hA (norm_pos_iff.mpr hn)]
    exact hc0 (by simpa [hx0] using hx.symm)

end PencilBlocks

namespace PencilShiftTest

abbrev Arr := ℕ → ℕ → ℂ

def delay (v : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => v n

def hardy (f : Arr) (n j : ℕ) : ℂ := delay (fun m => f m j) n

def pencil (ρ : ℂ) (f : Arr) (n j : ℕ) : ℂ :=
  hardy f n j - ρ * delay (f n) j

def U (f : Arr) (n : ℕ) : ℕ → ℂ
  | 0 => delay (fun m => f m 0) n
  | j+1 => f n (j+1)

def V (ρ : ℂ) (f : Arr) (n : ℕ) : ℕ → ℂ
  | 0 => f n 0
  | j+1 => hardy f n (j+1) - ρ * f n j

theorem product (ρ : ℂ) (f : Arr) : U (V ρ f) = pencil ρ f := by
  funext n j
  cases j with
  | zero => cases n <;> simp [U, V, pencil, hardy, delay]
  | succ j => rfl

theorem commute_hardy (ρ : ℂ) (f : Arr) :
    U (hardy f) = hardy (U f) ∧ V ρ (hardy f) = hardy (V ρ f) := by
  constructor
  · funext n j
    cases j <;> cases n <;> rfl
  · funext n j
    cases j <;> cases n <;> simp [V, hardy, delay]

theorem U_range (f : Arr) : (∃ g, U g = f) ↔ f 0 0 = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    rfl
  · intro hf
    let g (n : ℕ) : ℕ → ℂ
      | 0 => f (n+1) 0
      | j+1 => f n (j+1)
    refine ⟨g, ?_⟩
    funext n j
    cases j with
    | zero =>
      cases n with
      | zero => exact hf.symm
      | succ n => rfl
    | succ j => rfl

theorem U_injective : Function.Injective U := by
  intro f g h
  funext n j
  cases j with
  | zero => exact congrArg (fun w : Arr => w (n+1) 0) h
  | succ j => exact congrArg (fun w : Arr => w n (j+1)) h

theorem V_annihilator (ρ : ℂ) (g : Arr) : V ρ g 0 1 + ρ * V ρ g 0 0 = 0 := by
  simp [V, hardy, delay]

def impulse (j : ℕ) (n k : ℕ) : ℂ := if n = 0 ∧ k = j then 1 else 0

theorem factors_proper (ρ : ℂ) :
    ¬ Function.Surjective U ∧ ¬ Function.Surjective (V ρ) := by
  constructor
  · intro hs
    have h := (U_range (impulse 0)).1 (hs _)
    simpa [impulse] using h
  · intro hs
    obtain ⟨g, hg⟩ := hs (impulse 1)
    have h := V_annihilator ρ g
    rw [hg] at h
    simpa [impulse] using h

theorem energy_delay (v : ℕ → ℂ) (hv : Summable fun n : ℕ => ‖v n‖ ^ 2) :
    (∑' n : ℕ, ‖delay v n‖ ^ 2) = ∑' n : ℕ, ‖v n‖ ^ 2 := by
  have hs : Summable fun n : ℕ => ‖delay v n‖ ^ 2 := (summable_nat_add_iff 1).1 hv
  rw [hs.tsum_eq_zero_add]
  simp [delay]

theorem U_energy (f : Arr) (h : Summable fun n : ℕ => ‖f n 0‖ ^ 2) :
    (∑' j : ℕ, ∑' n : ℕ, ‖U f n j‖ ^ 2) = ∑' j : ℕ, ∑' n : ℕ, ‖f n j‖ ^ 2 := by
  apply tsum_congr
  intro j
  cases j with
  | zero => exact energy_delay _ h
  | succ j => rfl

end PencilShiftTest
```
