```lean
noncomputable def fhMean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card α : ℝ)

def fhBit (s x : Bool) : ℝ := if s then (if x then 1 else -1) else 1

noncomputable def fhChi {n : ℕ} (s x : Cube n) : ℝ :=
  ∏ i, fhBit (s i) (x i)

noncomputable def fhCoef {n : ℕ} (g : Cube n → ℝ) (s : Cube n) : ℝ :=
  fhMean (fun x => g x * fhChi s x)

def fhLevel {n : ℕ} (s : Cube n) : ℕ :=
  (Finset.univ.filter fun i => s i = true).card

noncomputable def fhWalshTail {n : ℕ} (g : Cube n → ℝ) (k : ℕ) : ℝ :=
  ∑ s : Cube n, if k ≤ fhLevel s then (fhCoef g s)^2 else 0

def fhSignedBucket {n m : ℕ} (h : Fin n → Fin m) (σ : Cube n) (x : Cube m) :
    Cube n := fun i => if σ i then x (h i) else !(x (h i))

def fhShift {n : ℕ} (t x : Cube n) : Cube n := fun i =>
  if t i then x i else !(x i)

def fhHashStep {n m : ℕ} (j : Fin m) (h : Fin n → Fin m) : Cube n :=
  fun i => decide (h i ≠ j)

noncomputable def fhHits {n m : ℕ} (v : Cube n → ℝ) (h : Fin n → Fin m)
    (x : Cube m) : Finset (Cube n) :=
  Finset.univ.filter fun τ => v (fhSignedBucket h τ x) ≠ 0

theorem fhHits_nonempty {n m : ℕ} (v : Cube n → ℝ) (hv : ∃ y, v y ≠ 0)
    (h : Fin n → Fin m) (x : Cube m) : (fhHits v h x).Nonempty := by
  obtain ⟨y, hy⟩ := hv
  refine ⟨fhSignedBucket h y x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have he : fhSignedBucket h (fhSignedBucket h y x) x = y := by
    funext i
    cases ht : y i <;> cases hx : x (h i) <;> simp [fhSignedBucket, ht, hx]
  rwa [he]

noncomputable def fhPick {α β : Type*} [LinearOrder β]
    (A : Finset α) (hA : A.Nonempty) (π : α ≃ β) : α :=
  Classical.choose (Finset.exists_min_image A (fun x => π x) hA)

noncomputable def fhLabel {α : Type*} (σ : α → Bool) (a : α) : ℝ :=
  if σ a then 1 else -1

noncomputable def fhFirstSign {n : ℕ} :
    List (MvPolynomial (Fin n) ℝ) → Cube n → ℝ
  | [], _ => 1
  | a :: l, x => if polynomialValue a x = 0 then fhFirstSign l x
      else thresholdSign (polynomialValue a x)

noncomputable def fhCompleted {n m N : ℕ} (v : Cube n → ℝ) (hv : ∃ y, v y ≠ 0)
    (h : Fin n → Fin m) (π : Cube n ≃ Fin N) (σ : Cube n → Bool) (x : Cube m) : ℝ :=
  let τ := fhPick (fhHits v h x) (fhHits_nonempty v hv h x) π
  fhLabel σ τ * vcG (v (fhSignedBucket h τ x))

noncomputable def fhJump {m : ℕ} (f : Cube m → ℝ) (j : Fin m) (x : Cube m) : ℝ :=
  if f x ≠ f (flipAt j x) then 1 else 0

def fhWitnessStatement : Prop :=
  ∀ (n d k : ℕ), 1 ≤ k → ∀ p : MvPolynomial (Fin n) ℝ,
    IsMultilinear p → p.totalDegree ≤ d → (∃ y, polynomialValue p y ≠ 0) →
    let g := fun y => vcG (polynomialValue p y)
    ∃ q : MvPolynomial (Fin (2*k)) ℝ, IsMultilinear q ∧ q.totalDegree ≤ min d (2*k) ∧
      2*((2*k : ℕ) : ℝ)*fhWalshTail g k ≤
        9*fhMean (fun y => (g y)^2)*averageSensitivity (polynomialThreshold q)

section Assemble

variable
  (bucket : ∀ {n m d : ℕ} (p : MvPolynomial (Fin n) ℝ),
    IsMultilinear p → p.totalDegree ≤ d →
    ∀ (h : Fin n → Fin m) (σ : Cube n) (b : ℝ),
    ∃ q : MvPolynomial (Fin m) ℝ, IsMultilinear q ∧ q.totalDegree ≤ min d m ∧
      ∀ x : Cube m, polynomialValue q x = b * polynomialValue p (fhSignedBucket h σ x))
  (lexPTF : ∀ {n d : ℕ} (l : List (MvPolynomial (Fin n) ℝ)),
    (∀ a ∈ l, IsMultilinear a ∧ a.totalDegree ≤ d) →
    ∃ p : MvPolynomial (Fin n) ℝ, IsMultilinear p ∧ p.totalDegree ≤ d ∧
      ∀ x, polynomialThreshold p x = fhFirstSign l x)
  (realize : ∀ {n m N D : ℕ} (v : Cube n → ℝ) (hv : ∃ y, v y ≠ 0)
    (h : Fin n → Fin m) (π : Cube n ≃ Fin N) (σ : Cube n → Bool),
    (∀ τ : Cube n, ∃ q : MvPolynomial (Fin m) ℝ, IsMultilinear q ∧ q.totalDegree ≤ D ∧
      ∀ x, polynomialValue q x = fhLabel σ τ * v (fhSignedBucket h τ x)) →
    (∀ l : List (MvPolynomial (Fin m) ℝ), (∀ a ∈ l, IsMultilinear a ∧ a.totalDegree ≤ D) →
      ∃ q : MvPolynomial (Fin m) ℝ, IsMultilinear q ∧ q.totalDegree ≤ D ∧
        ∀ x, polynomialThreshold q x = fhFirstSign l x) →
    ∃ q : MvPolynomial (Fin m) ℝ, IsMultilinear q ∧ q.totalDegree ≤ D ∧
      polynomialThreshold q = fhCompleted v hv h π σ)
  (countEdge : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [LinearOrder β]
    (A B : Finset α) (hA : A.Nonempty) (hB : B.Nonempty) (u v : α → ℝ),
    (∀ z ∈ A, u z = 1 ∨ u z = -1) → (∀ z ∈ B, v z = 1 ∨ v z = -1) →
    2 * ((A ∪ B).card : ℝ) * (∑ π : α ≃ β, ∑ σ : α → Bool,
      if fhLabel σ (fhPick A hA π) * u (fhPick A hA π) ≠
         fhLabel σ (fhPick B hB π) * v (fhPick B hB π) then (1 : ℝ) else 0) =
      (Fintype.card (α ≃ β) : ℝ) * (Fintype.card (α → Bool) : ℝ) *
        (((A ∪ B).card : ℝ) - ∑ z ∈ A ∩ B, u z * v z))
  (loss : ∀ {n m : ℕ} {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (v : Cube n → ℝ) (h : Fin n → Fin m) (x : Cube m) (j : Fin m)
    (F : α → β → Cube m → ℝ),
    (2 * ((fhHits v h x ∪ fhHits v h (flipAt j x)).card : ℝ) *
      (∑ a, ∑ b, if F a b x ≠ F a b (flipAt j x) then (1 : ℝ) else 0) =
      (Fintype.card α : ℝ)*(Fintype.card β : ℝ) *
        (((fhHits v h x ∪ fhHits v h (flipAt j x)).card : ℝ) -
          ∑ τ ∈ fhHits v h x ∩ fhHits v h (flipAt j x),
            vcG (v (fhSignedBucket h τ x)) * vcG (v (fhSignedBucket h τ (flipAt j x))))) →
    let ρ := fhMean (fun y => (vcG (v y))^2)
    4*(ρ - fhMean (fun y => vcG (v y) * vcG (v (fhShift (fhHashStep j h) y)))) ≤
      9*ρ*fhMean (fun a => fhMean (fun b =>
        if F a b x ≠ F a b (flipAt j x) then (1 : ℝ) else 0)))
  (tail : ∀ {n k : ℕ} (g : Cube n → ℝ), 1 ≤ k → ∀ j : Fin (2*k),
    let R := fhMean (fun h : Fin n → Fin (2*k) =>
      fhMean (fun x => g x * g (fhShift (fhHashStep j h) x)))
    0 ≤ R ∧ fhWalshTail g k ≤ 2 * (fhMean (fun x => (g x)^2) - R))
  (extractW : ∀ {m : ℕ} {H A B : Type} [Fintype H] [Nonempty H]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (ρ W : ℝ) (R : H → Fin m → ℝ) (F : H → A → B → Cube m → ℝ),
    (∀ j, W ≤ 2*(ρ - fhMean (fun h => R h j))) →
    (∀ h j x, 4*(ρ - R h j) ≤ 9*ρ*fhMean (fun a =>
      fhMean (fun b => fhJump (F h a b) j x))) →
    ∃ h a b, 2*(m : ℝ)*W ≤ 9*ρ*averageSensitivity (F h a b))

include bucket lexPTF realize countEdge loss tail extractW in
theorem fhAssembleWitness : fhWitnessStatement := by
  classical
  intro n d k hk p hp hd hv
  let m := 2*k
  let N := Fintype.card (Cube n)
  letI : Nonempty (Fin m) := ⟨⟨0, by dsimp [m]; omega⟩⟩
  letI : Nonempty (Cube n ≃ Fin N) := ⟨Fintype.equivFin (Cube n)⟩
  let v := polynomialValue p
  let g (y : Cube n) := vcG (v y)
  let ρ := fhMean (fun y => (g y)^2)
  let R (h : Fin n → Fin m) (j : Fin m) := fhMean (fun y => g y * g (fhShift (fhHashStep j h) y))
  let F (h : Fin n → Fin m) (π : Cube n ≃ Fin N) (σ : Cube n → Bool) :=
    fhCompleted v hv h π σ
  have ht (j : Fin m) : fhWalshTail g k ≤ 2*(ρ - fhMean (fun h => R h j)) :=
    (tail g hk j).2
  have edge (h : Fin n → Fin m) (j : Fin m) (x : Cube m) :
      4*(ρ-R h j) ≤ 9*ρ*fhMean (fun π => fhMean (fun σ => fhJump (F h π σ) j x)) := by
    let u (z : Cube m) (τ : Cube n) := vcG (v (fhSignedBucket h τ z))
    have active (z : Cube m) (τ : Cube n) (hτ : τ ∈ fhHits v h z) :
        u z τ = 1 ∨ u z τ = -1 := by
      have hn : v (fhSignedBucket h τ z) ≠ 0 := (Finset.mem_filter.mp hτ).2
      by_cases hs : 0 ≤ v (fhSignedBucket h τ z) <;> simp [u, vcG, thresholdSign, hn, hs]
    apply loss v h x j (F h)
    exact countEdge (β := Fin N) _ _ (fhHits_nonempty v hv h x)
      (fhHits_nonempty v hv h (flipAt j x)) (u x) (u (flipAt j x))
      (active x) (active (flipAt j x))
  obtain ⟨h, π, σ, hw⟩ := extractW ρ (fhWalshTail g k) R F ht edge
  obtain ⟨q, hq, hqd, hF⟩ := realize (D := min d m) v hv h π σ
    (fun τ => bucket p hp hd h τ (fhLabel σ τ)) (fun l hl => lexPTF l hl)
  refine ⟨q, hq, hqd, ?_⟩
  rw [hF]
  exact hw

end Assemble

theorem fhTailConstant {k d : ℕ} (hk : 1 ≤ k) (W ρ C I : ℝ)
    (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hw : 2*((2*k : ℕ) : ℝ)*W ≤ 9*ρ*I)
    (hI : I ≤ C*((min d (2*k) : ℕ) : ℝ)*Real.sqrt ((2*k : ℕ) : ℝ)) :
    Real.sqrt (k : ℝ)*W ≤ (9*Real.sqrt 2/4)*C*(d : ℝ)*ρ := by
  have hd : ((min d (2*k) : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast min_le_left d (2*k)
  have hup := hI.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hC)
    (Real.sqrt_nonneg _))
  have h := hw.trans (mul_le_mul_of_nonneg_left hup (by positivity))
  push_cast at h
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  apply (mul_le_mul_iff_of_pos_right (Real.sqrt_pos.mpr hkR)).mp
  calc
    (Real.sqrt (k : ℝ)*W)*Real.sqrt (k : ℝ) = (k : ℝ)*W := by
      rw [mul_right_comm, ← sq, Real.sq_sqrt hkR.le]
    _ ≤ _ := by linarith only [h]

theorem fhP_tail_of_witness (witness : fhWitnessStatement) (hP : P) :
    ∃ K : ℝ, ∀ (n d k : ℕ), 1 ≤ d → 1 ≤ k → ∀ p : MvPolynomial (Fin n) ℝ,
      IsMultilinear p → p.totalDegree ≤ d →
      let g := fun y => vcG (polynomialValue p y)
      Real.sqrt (k : ℝ) * fhWalshTail g k ≤ K * (d : ℝ) * fhMean (fun y => (g y)^2) := by
  obtain ⟨C, hC⟩ := hP
  refine ⟨(9*Real.sqrt 2/4)*max C 0, ?_⟩
  intro n d k hd hk p hml hdeg
  classical
  by_cases hv : ∃ y, polynomialValue p y ≠ 0
  · obtain ⟨q, hq, hqd, hw⟩ := witness n d k hk p hml hdeg hv
    have hm : 1 ≤ 2*k := by omega
    have hi := hC (2*k) (min d (2*k)) hm (le_min hd hm) (min_le_right _ _) q hq hqd
    apply fhTailConstant hk _ _ (max C 0) _ _ (le_max_right _ _) hw
    · exact div_nonneg (Finset.sum_nonneg fun y _ => sq_nonneg _) (Nat.cast_nonneg _)
    · exact hi.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))
  · push_neg at hv
    simp [hv, vcG, fhWalshTail, fhCoef, fhMean]
```
