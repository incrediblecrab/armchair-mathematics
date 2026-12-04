```lean
theorem tri_layer_criterion {ι : Type} {m : ℕ} (p : ι → Fin 3 → Fin m) (s : Finset ι) :
    (s.card = m ∧ ∀ (j : Fin 3) (i : Fin m), Odd ((s.filter (fun e => p e j = i)).card)) ↔
      ∀ j : Fin 3, Function.Bijective (fun e : ↥s => p e.val j) := by
  classical
  constructor
  · rintro ⟨hs, ho⟩ j
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_, by simpa using hs⟩
    intro i
    obtain ⟨k, hk⟩ := ho j i
    have hp : 0 < (s.filter (fun e => p e j = i)).card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hp
    obtain ⟨hes, hei⟩ := Finset.mem_filter.mp he
    exact ⟨⟨e, hes⟩, hei⟩
  · intro h
    constructor
    · simpa using Fintype.card_congr (Equiv.ofBijective _ (h 0))
    · intro j i
      obtain ⟨e, he⟩ := (h j).surjective i
      have hf : s.filter (fun a => p a j = i) = {e.val} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨ha, hai⟩
          have heq : (⟨a, ha⟩ : ↥s) = e := (h j).injective (hai.trans he.symm)
          exact congrArg Subtype.val heq
        · rintro rfl
          exact ⟨e.property, he⟩
      rw [hf]
      exact ⟨0, by simp⟩

noncomputable def triEnum {ι K : Type} [Fintype ι] [CommSemiring K]
    (accept : Finset ι → Prop) : MvPolynomial ι K := by
  classical
  exact ∑ s ∈ (Finset.univ : Finset ι).powerset,
    if accept s then ∏ e ∈ s, X e else 0

theorem tri_matching_layer {ι K : Type} [Fintype ι] [CommSemiring K] {m : ℕ}
    (p : ι → Fin 3 → Fin m) :
    homogeneousComponent m (triEnum (K := K) (fun s =>
      ∀ (j : Fin 3) (i : Fin m), Odd ((s.filter (fun e => p e j = i)).card))) =
    triEnum (K := K) (fun s => ∀ j : Fin 3, Function.Bijective (fun e : ↥s => p e.val j)) := by
  classical
  unfold triEnum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hh : (∏ e ∈ s, (X e : MvPolynomial ι K)).IsHomogeneous s.card := by
    simpa using MvPolynomial.IsHomogeneous.prod s (fun e => (X e : MvPolynomial ι K))
      (fun _ => 1) (fun e _ => isHomogeneous_X K e)
  have hc : homogeneousComponent m (∏ e ∈ s, (X e : MvPolynomial ι K)) =
      if m = s.card then ∏ e ∈ s, X e else 0 := homogeneousComponent_of_mem hh
  by_cases hm : ∀ j : Fin 3, Function.Bijective (fun e : ↥s => p e.val j)
  · obtain ⟨hs, ho⟩ := (tri_layer_criterion p s).mpr hm
    simp [hm, ho, hc, hs]
  · by_cases ho : ∀ (j : Fin 3) (i : Fin m), Odd ((s.filter (fun e => p e j = i)).card)
    · have hne : m ≠ s.card := fun h => hm ((tri_layer_criterion p s).mp ⟨h.symm, ho⟩)
      simp [hm, ho, hc, hne]
    · simp [hm, ho]

-- Choose the partner of the least remaining port, then pair the rest.
def triCliqueWays : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * triCliqueWays n

theorem triCliqueWays_mod : ∀ n, triCliqueWays n % 2 = if n % 2 = 0 then 1 else 0
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    change ((n + 1) * triCliqueWays n) % 2 = _
    rw [Nat.mul_mod, triCliqueWays_mod n]
    by_cases h : n % 2 = 0
    · have h₁ : (n + 1) % 2 = 1 := by omega
      have h₂ : (n + 2) % 2 = 0 := by omega
      simp [h, h₁, h₂]
    · have h₂ : (n + 2) % 2 ≠ 0 := by omega
      simp [h, h₂]

theorem tri_port_signature (d k b : ℕ) (hk : k ≤ d) (hb : b < 2) :
    triCliqueWays (d + (d + b) % 2 - k) % 2 = if k % 2 = b then 1 else 0 := by
  rw [triCliqueWays_mod]
  have h : (d + (d + b) % 2 - k) % 2 = 0 ↔ k % 2 = b := by omega
  simp only [h]
```
