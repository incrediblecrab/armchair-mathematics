```lean
namespace PacketSynthesis

/-- A column may introduce a fresh cube coordinate if it gives the same
    pair parity throughout each cancellation packet. -/
def Allowed {α β : Type*} (tag : α × α → β) (z : β) (v : α → Bool) : Prop :=
  ∃ r : β → Bool, r z = false ∧
    ∀ p : α × α, (v p.1 != v p.2) = r (tag p)

def load {α κ : Type*} [Fintype κ] (v : κ → α → Bool) (m : κ → ℕ) (a : α) : ℕ :=
  ∑ c, if v c a then m c else 0

def levelWeight {α κ : Type*} [Fintype α] [Fintype κ]
    (v : κ → α → Bool) (m : κ → ℕ) (w : α → ℤ) (k : ℕ) : ℤ :=
  ∑ a ∈ Finset.univ.filter (fun a => load v m a = k), w a

private def bits {ι : Type*} [Fintype ι] (b : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i => b i = true

private theorem bitProduct {ι : Type*} [Fintype ι] (u v r : ι → Bool)
    (h : ∀ i, (u i != v i) = r i) (x : Cube ι) :
    character (bits u) x * character (bits v) x = character (bits r) x := by
  classical
  simp only [bits, character, Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← h i]
  cases hu : u i <;> cases hv : v i <;> cases hx : x i <;> norm_num [sign]

private noncomputable def realize {α ι : Type*} [Fintype α] [Fintype ι]
    (w : α → ℤ) (M : ℤ) (C : ι → α → Bool) (x : Cube ι) : ℝ :=
  (M : ℝ)⁻¹ * ∑ a, (w a : ℝ) * character (bits (fun i => C i a)) x

private theorem realize_boolean {α β ι : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Fintype ι] (tag : α × α → β) (z : β)
    (w : α → ℤ) (M : ℤ) (hM : 0 < M)
    (mass : ∀ b, (∑ p ∈ Finset.univ.filter (fun p : α × α => tag p = b),
      w p.1 * w p.2) = if b = z then M^2 else 0)
    (C : ι → α → Bool) (hc : ∀ i, Allowed tag z (C i)) :
    IsBoolean (realize w M C) := by
  classical
  have choices : ∀ i, ∃ r : β → Bool, r z = false ∧
      ∀ p : α × α, (C i p.1 != C i p.2) = r (tag p) := hc
  choose r hr0 hr using choices
  intro x
  let V (a : α) := (w a : ℝ) * character (bits (fun i => C i a)) x
  let W (p : α × α) := (w p.1 : ℝ) * (w p.2 : ℝ)
  let R (b : β) := character (bits (fun i => r i b)) x
  have hz : bits (fun i => r i z) = ∅ := by ext i; simp [bits, hr0]
  have hR : R z = 1 := by simp [R, hz, character]
  have pair (a b : α) : V a * V b = W (a,b) * R (tag (a,b)) := by
    have H : character (bits (fun i => C i a)) x * character (bits (fun i => C i b)) x =
        R (tag (a,b)) :=
      bitProduct _ _ _ (fun i => hr i (a,b)) x
    dsimp only [V, W]
    rw [← H]
    ring
  have square : (∑ a, V a)^2 = ∑ p : α × α, W p * R (tag p) := by
    rw [pow_two, Finset.sum_mul, Fintype.sum_prod_type]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => pair a b
  have fiber (b : β) :
      (∑ p ∈ Finset.univ.filter (fun p : α × α => tag p = b), W p) =
        if b = z then (M : ℝ)^2 else 0 := by
    dsimp only [W]
    have H := mass b
    by_cases e : b = z
    · rw [if_pos e] at H ⊢
      exact_mod_cast H
    · rw [if_neg e] at H ⊢
      exact_mod_cast H
  have total : (∑ p : α × α, W p * R (tag p)) = (M : ℝ)^2 := calc
    _ = ∑ p : α × α, ∑ b : β, if tag p = b then W p * R b else 0 := by simp
    _ = ∑ b : β, ∑ p : α × α, if tag p = b then W p * R b else 0 := Finset.sum_comm
    _ = ∑ b : β, (if b = z then (M : ℝ)^2 else 0) * R b := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.sum_filter, ← Finset.sum_mul, fiber]
    _ = _ := by simp [ite_mul, hR]
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have H : (realize w M C x)^2 = 1 := by
    change ((M : ℝ)⁻¹ * ∑ a, V a)^2 = 1
    rw [mul_pow, square, total, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hMr)]
  have he : (realize w M C x + 1) * (realize w M C x - 1) = 0 := by
    nlinarith only [H]
  rcases mul_eq_zero.mp he with h | h
  · exact Or.inl (by linarith only [h])
  · exact Or.inr (by linarith only [h])

private theorem clipSum {κ : Type*} (s : Finset κ) (g : κ → ℕ) :
    min 2 (∑ c ∈ s, min 2 (g c)) = min 2 (∑ c ∈ s, g c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    omega

/-- Integer synthesis test. Rows are signed spectral terms, not input points.
    Neither distinct row masks nor a rank condition on the chosen columns is
    required. Multiplicities above two never improve the search: two copies
    preserve both reported scores and can only lower the degree. -/
theorem packet_seed {α β κ : Type*} [Fintype α] [Fintype β] [DecidableEq β] [Fintype κ]
    (tag : α × α → β) (z : β) (w : α → ℤ) (M : ℤ) (hM : 0 < M)
    (mass : ∀ b, (∑ p ∈ Finset.univ.filter (fun p : α × α => tag p = b),
      w p.1 * w p.2) = if b = z then M^2 else 0)
    (v : κ → α → Bool) (legal : ∀ c, Allowed tag z (v c))
    (m : κ → ℕ) (d : ℕ) (cap : ∀ a, load v m a ≤ d) :
    ∃ (n : ℕ) (f : Cube (Fin n) → ℝ),
      n ≤ 2 * Fintype.card κ ∧ IsBoolean f ∧ fourierDegree f ≤ d ∧
      average f = (levelWeight v m w 0 : ℝ) / M ∧
      singletonSum f = (levelWeight v m w 1 : ℝ) / M := by
  classical
  let m' (c : κ) := min 2 (m c)
  let I := (c : κ) × Fin (m' c)
  let n := Fintype.card I
  let e : Fin n ≃ I := (Fintype.equivFin I).symm
  let C (i : Fin n) := v (e i).1
  let row (a : α) := bits (fun i => C i a)
  let f := realize w M C
  have cardRow (a : α) : (row a).card = load v m' a := calc
    _ = ∑ i : Fin n, (if v (e i).1 a then (1 : ℕ) else 0) := by
      simp [row, C, bits, ← Finset.sum_filter]
    _ = ∑ i : I, (if v i.1 a then (1 : ℕ) else 0) :=
      e.sum_comp (fun i : I => if v i.1 a then (1 : ℕ) else 0)
    _ = _ := by
      change (∑ i : (c : κ) × Fin (m' c), _) = _
      rw [Fintype.sum_sigma]
      unfold load
      apply Finset.sum_congr rfl
      intro c _
      cases h : v c a <;> simp [h]
  have rowCap (a : α) : (row a).card ≤ d := by
    rw [cardRow]
    apply le_trans _ (cap a)
    apply Finset.sum_le_sum
    intro c _
    cases h : v c a <;> simp [h, m']
  have clipped (a : α) : min 2 (load v m' a) = min 2 (load v m a) := by
    have pt (c : κ) : (if v c a then m' c else 0) =
        min 2 (if v c a then m c else 0) := by cases h : v c a <;> simp [h, m']
    unfold load
    simp_rw [pt]
    exact clipSum _ _
  have small (a : α) (k : ℕ) (hk : k ≤ 1) :
      (row a).card = k ↔ load v m a = k := by
    rw [cardRow]
    have := clipped a
    omega
  have score (k : ℕ) (hk : k ≤ 1) :
      (∑ a, if (row a).card = k then (w a : ℝ) else 0) =
        (levelWeight v m w k : ℝ) := by
    simp only [small _ k hk, levelWeight, Int.cast_sum, Finset.sum_filter]
  have coef (s : Finset (Fin n)) : fourierCoeff f s =
      (M : ℝ)⁻¹ * ∑ a, if row a = s then (w a : ℝ) else 0 := by
    dsimp only [f, realize, row]
    rw [pack_coeff_scale, pack_coeff_sum]
    simp only [pack_coeff_scale, pack_coeff_ch, mul_ite, mul_one, mul_zero]
  refine ⟨n, f, ?_, realize_boolean tag z w M hM mass C (fun i => legal (e i).1),
    ?_, ?_, ?_⟩
  · change Fintype.card ((c : κ) × Fin (m' c)) ≤ 2 * Fintype.card κ
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _c : κ, (2 : ℕ) := Finset.sum_le_sum fun c _ => by
        simpa only [Fintype.card_fin] using min_le_left 2 (m c)
      _ = _ := by simp [mul_comm]
  · apply Finset.sup_le
    intro s hs
    by_contra! h
    have ne (a : α) : row a ≠ s := by
      intro eq
      have hh := rowCap a
      rw [eq] at hh
      omega
    exact (Finset.mem_filter.mp hs).2 (by simp [coef, ne])
  · have H : fourierCoeff f ∅ = average f := by
      rw [coeffAvg (inferInstance : Fintype (Cube (Fin n)))]
      simp [character]
    rw [← H, coef]
    simp only [← Finset.card_eq_zero]
    rw [score 0 (by decide)]
    ring
  · have oneRow (s : Finset (Fin n)) (b : ℝ) :
        (∑ i : Fin n, if s = {i} then b else 0) = if s.card = 1 then b else 0 := by
      by_cases h : s.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
        simp
      · have ne (i : Fin n) : s ≠ {i} := by rintro rfl; simp at h
        simp [ne, h]
    unfold singletonSum
    simp_rw [coef]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [oneRow]
    rw [score 1 (by decide)]
    ring

end PacketSynthesis
```
