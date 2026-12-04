```lean
namespace PairTraffic

private theorem traffic {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
    (x : X) (move : X → I → X)
    (comm : ∀ y i k, move (move y i) k = move (move y k) i)
    (u : X → J → ℝ) (G : J → Finset I) (c b R : ℝ)
    (hc : 0 < c) (hb : 0 ≤ b) (hu : ∀ y j, 0 ≤ u y j)
    (cap : ∀ y, (∑ j, u y j) ≤ R)
    (ports : ∀ j, ((G j).card : ℝ) ≤ b)
    (loss : ∀ y j, (∑ k, max 0 (u y j - u (move y k) j)) ≤ c * u y j) :
    (∑ j, ∑ i ∈ G j, u (move x i) j) ≤ (4*c + 2*b)*R := by
  classical
  let N : ℝ := Fintype.card I
  let mass (y : X) := ∑ j, u y j
  let flow (y : X) := ∑ j, ∑ i ∈ G j, u (move y i) j
  have account (D : Finset I) (w : ℝ) (v : I → ℝ) :
      N*w + (∑ i ∈ D, v i) ≤
        (∑ i, v i) + (∑ i, max 0 (w - v i)) + (D.card : ℝ)*w := by
    have gate (g : I → ℝ) :
        (∑ i, if i ∈ D then g i else 0) = ∑ i ∈ D, g i := by
      have eq : Finset.univ.filter (fun i : I => i ∈ D) = D := by ext; simp
      rw [← Finset.sum_filter, eq]
    have each (i : I) :
        w + (if i ∈ D then v i else 0) ≤
          v i + max 0 (w-v i) + (if i ∈ D then w else 0) := by
      by_cases h : i ∈ D
      · simp only [if_pos h]
        linarith only [le_max_left (0:ℝ) (w-v i)]
      · simp only [if_neg h, add_zero]
        linarith only [le_max_right (0:ℝ) (w-v i)]
    simpa only [Finset.sum_add_distrib, gate, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, N] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  have persist (y : X) (j : J) :
      N*u y j ≤ (∑ k, u (move y k) j) + c*u y j := by
    have h := account ∅ (u y j) (fun i => u (move y i) j)
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero] at h
    linarith only [h, loss y j]
  have entry (y : X) (j : J) :
      N*u y j + (∑ i ∈ G j, u (move y i) j) ≤
        (∑ k, u (move y k) j) + (c+b)*u y j := by
    have h := account (G j) (u y j) (fun i => u (move y i) j)
    linarith only [h, loss y j, mul_le_mul_of_nonneg_right (ports j) (hu y j)]
  have driftM (y : X) :
      N*mass y + flow y ≤ (∑ k, mass (move y k)) + (c+b)*mass y := by
    have swap : (∑ k, mass (move y k)) = ∑ j, ∑ k, u (move y k) j := by
      dsimp only [mass]
      rw [Finset.sum_comm]
    rw [swap]
    simpa only [mass, flow, Finset.mul_sum, Finset.sum_add_distrib] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => entry y j)
  have driftF (y : X) :
      N*flow y ≤ (∑ k, flow (move y k)) + c*flow y := by
    have swap : (∑ k, flow (move y k)) =
        ∑ j, ∑ i ∈ G j, ∑ k, u (move (move y i) k) j := by
      dsimp only [flow]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => congrArg (fun z => u z j) (comm y k i)
    rw [swap]
    simpa only [flow, Finset.mul_sum, Finset.sum_add_distrib] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
        Finset.sum_le_sum (s := G j) (fun i _ => persist (move y i) j))
  let pot (y : X) := flow y + (2*c)*mass y
  obtain ⟨z, _, peak⟩ := (Finset.univ : Finset X).exists_max_image pot
    ⟨x, Finset.mem_univ _⟩
  have capped : (∑ k, flow (move z k)) + (2*c)*(∑ k, mass (move z k)) ≤
      N*(flow z + (2*c)*mass z) := by
    calc
      _ ≤ N*flow z + (2*c)*(N*mass z) := by
        simpa only [pot, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, N] using
          Finset.sum_le_sum (s := Finset.univ) (fun k _ => peak (move z k) (Finset.mem_univ _))
      _ = _ := by ring
  have ht : 0 ≤ 2*c := by positivity
  have bound : flow z ≤ 2*((c+b)*mass z) := by
    by_contra! bad
    linarith only [mul_lt_mul_of_pos_left bad hc, capped, driftF z,
      mul_le_mul_of_nonneg_left (driftM z) ht]
  have hx : 0 ≤ mass x := Finset.sum_nonneg fun j _ => hu x j
  calc
    flow x ≤ pot x := le_add_of_nonneg_right (mul_nonneg ht hx)
    _ ≤ pot z := peak x (Finset.mem_univ _)
    _ ≤ (4*c+2*b)*mass z := by dsimp only [pot]; linarith only [bound]
    _ ≤ (4*c+2*b)*R := mul_le_mul_of_nonneg_left (cap z) (by positivity)

/-- At any input, the number of ordered inclusion-minimal sensitive pairs is
at most `10 * sensitivity f ^ 2`, even when the pairs overlap. -/
theorem ordered_minimal_pairs {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) :
    (∑ j : I, (Finset.univ.filter (fun i : I =>
      f (flip x {i}) = f x ∧ f (flip x {j}) = f x ∧
        f (flip (flip x {j}) {i}) ≠ f x)).card) ≤ 10 * sensitivity f ^ 2 := by
  classical
  let M (y : I → Bool) (i : I) := flip y {i}
  have swapFlip (y : I → Bool) (A B : Finset I) :
      flip (flip y A) B = flip (flip y B) A := by
    funext a
    by_cases ha : a ∈ A <;> by_cases hb : a ∈ B <;> simp [flip, ha, hb]
  have comm (y : I → Bool) (i k : I) : M (M y i) k = M (M y k) i :=
    swapFlip y {i} {k}
  let D (y : I → Bool) := Finset.univ.filter (fun j : I => f (M y j) ≠ f y)
  let G (j : I) := Finset.univ.filter (fun i : I =>
    f (M x i) = f x ∧ f (M x j) = f x ∧ f (M (M x j) i) ≠ f x)
  let s := sensitivity f
  change (∑ j, (G j).card) ≤ 10 * s ^ 2
  have memD (y : I → Bool) (i : I) : i ∈ D y ↔ f (M y i) ≠ f y := by simp [D]
  have size (y : I → Bool) : (D y).card ≤ s :=
    Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ y)
  have pg (j : I) : (G j).card ≤ s := by
    apply le_trans (Finset.card_le_card (t := D (M x j)) ?_) (size _)
    intro i hi
    obtain ⟨_, same, diff⟩ := (Finset.mem_filter.mp hi).2
    exact (memD _ _).2 (by rwa [same])
  by_cases zero : s = 0
  · have allzero (j : I) : (G j).card = 0 := by have := pg j; omega
    simp [allzero, zero]
  have hs : (0:ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero zero
  let u (y : I → Bool) (j : I) : ℝ := if j ∈ D y then 1 else 0
  have prob (y : I → Bool) : (∑ j, u y j) = ((D y).card : ℝ) := by
    dsimp only [u]
    rw [← Finset.sum_filter]
    have eq : Finset.univ.filter (fun j : I => j ∈ D y) = D y := by ext; simp
    simp [eq]
  have damage (y : I → Bool) (j : I) :
      (∑ k, max 0 (u y j - u (M y k) j)) ≤ (2*(s:ℝ))*u y j := by
    by_cases hj : j ∈ D y
    · let E := Finset.univ.filter (fun k : I => j ∉ D (M y k))
      have sub : E ⊆ D y ∪ D (M y j) := by
        intro k hk
        by_contra absent
        have h₁ : k ∉ D y := fun h => absent (Finset.mem_union_left _ h)
        have h₂ : k ∉ D (M y j) := fun h => absent (Finset.mem_union_right _ h)
        have e₁ : f (M y k) = f y := not_ne_iff.mp (fun h => h₁ ((memD _ _).2 h))
        have e₂ : f (M (M y j) k) = f (M y j) :=
          not_ne_iff.mp (fun h => h₂ ((memD _ _).2 h))
        apply (Finset.mem_filter.mp hk).2
        apply (memD _ _).2
        rw [comm y k j, e₁, e₂]
        exact (memD _ _).1 hj
      have count : E.card ≤ 2*s := by
        have a := Finset.card_le_card sub
        have b := Finset.card_union_le (D y) (D (M y j))
        have d := size y
        have e := size (M y j)
        omega
      have term (k : I) : max 0 (u y j - u (M y k) j) =
          if j ∉ D (M y k) then (1:ℝ) else 0 := by
        by_cases h : j ∈ D (M y k) <;> simp [u, hj, h]
      simp_rw [term]
      rw [← Finset.sum_filter]
      have hreal : (E.card : ℝ) ≤ 2*(s:ℝ) := by exact_mod_cast count
      simpa [E, u, hj] using hreal
    · have hnon (k : I) : 0 ≤ u (M y k) j := by dsimp [u]; split <;> norm_num
      have term (k : I) : max 0 (u y j - u (M y k) j) = 0 := by
        apply max_eq_left
        simpa [u, hj] using (neg_nonpos.mpr (hnon k))
      calc
        (∑ k, max 0 (u y j - u (M y k) j)) = ∑ _k : I, (0:ℝ) :=
          Finset.sum_congr rfl fun k _ => term k
        _ ≤ _ := by simp [u, hj]
  have hit (j i : I) (hi : i ∈ G j) : u (M x i) j = 1 := by
    obtain ⟨same, _, diff⟩ := (Finset.mem_filter.mp hi).2
    have h : j ∈ D (M x i) := (memD _ _).2 (by rwa [comm x i j, same])
    simp [u, h]
  have t := traffic x M comm u G (2*(s:ℝ)) s s (by positivity) (by positivity)
    (fun y j => by dsimp [u]; split <;> norm_num)
    (fun y => by rw [prob]; exact_mod_cast size y)
    (fun j => by exact_mod_cast pg j) damage
  have value (j : I) : (∑ i ∈ G j, u (M x i) j) = ((G j).card : ℝ) := by
    calc
      _ = ∑ _i ∈ G j, (1:ℝ) := Finset.sum_congr rfl (fun i hi => hit j i hi)
      _ = _ := by simp
  simp_rw [value] at t
  have fin : (∑ j, ((G j).card : ℝ)) ≤ 10*(s:ℝ)^2 := by linarith only [t]
  exact_mod_cast fin

end PairTraffic
```
