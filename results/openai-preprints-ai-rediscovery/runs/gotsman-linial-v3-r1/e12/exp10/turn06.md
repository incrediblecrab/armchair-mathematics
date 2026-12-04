```lean
theorem pm_perm_offdiag (m : ℕ) (g : Fin m → Fin m → ℝ)
    (hd : ∀ i, g i i = 0) (i j : Fin m) (hij : i ≠ j) :
    (m : ℝ) * ((m : ℝ) - 1) * (∑ π : Equiv.Perm (Fin m), g (π i) (π j)) =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * (∑ u, ∑ v, g u v) := by
  classical
  let f (u v : Fin m) := ∑ π : Equiv.Perm (Fin m), g (π u) (π v)
  have inv (e : Equiv.Perm (Fin m)) (u v : Fin m) : f (e u) (e v) = f u v := by
    let ρ : Equiv.Perm (Equiv.Perm (Fin m)) :=
      { toFun := fun π => e.trans π
        invFun := fun π => e.symm.trans π
        left_inv := fun π => by ext a; simp
        right_inv := fun π => by ext a; simp }
    exact Equiv.sum_comp ρ (fun π => g (π u) (π v))
  have row (u v t : Fin m) (huv : u ≠ v) (hut : u ≠ t) : f u v = f u t := by
    simpa [Equiv.swap_apply_of_ne_of_ne huv hut] using (inv (Equiv.swap v t) u v).symm
  have exch (u v : Fin m) : f u v = f v u := by
    simpa using (inv (Equiv.swap u v) u v).symm
  have val (u v : Fin m) : f u v = f i j - (if v = u then f i j else 0) := by
    by_cases h : v = u
    · subst v; simp [f, hd]
    · rw [if_neg h, sub_zero]
      by_cases e : i = u
      · subst u; exact row i v j (Ne.symm h) hij
      · exact (row u v i (Ne.symm h) (Ne.symm e)).trans
          ((exch u i).trans (row i u j e hij))
  have total : (∑ u, ∑ v, f u v) = (m : ℝ) * ((m : ℝ)-1) * f i j := by
    calc
      _ = ∑ u : Fin m, ∑ v : Fin m, (f i j - (if v = u then f i j else 0)) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => val u v
      _ = _ := by simp [Finset.sum_sub_distrib]; ring
  have mass (π : Equiv.Perm (Fin m)) : (∑ u, ∑ v, g (π u) (π v)) = ∑ u, ∑ v, g u v := by
    calc
      _ = ∑ u, ∑ v, g (π u) v :=
        Finset.sum_congr rfl fun u _ => Equiv.sum_comp π (g (π u))
      _ = _ := Equiv.sum_comp π (fun t => ∑ v, g t v)
  calc
    _ = ∑ u, ∑ v, f u v := total.symm
    _ = ∑ π : Equiv.Perm (Fin m), ∑ u, ∑ v, g (π u) (π v) := by
      dsimp only [f]
      conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = _ := by simp [mass]

theorem pm_perm_centered_edge (m : ℕ) (x : Fin m → ℝ) (hx : ∑ v, x v = 0)
    (i j : Fin m) (hij : i ≠ j) :
    ((m : ℝ)-1) * (∑ π : Equiv.Perm (Fin m), (x (π i) - x (π j))^2) =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * (2 * ∑ v, (x v)^2) := by
  have row (u : Fin m) :
      (∑ v, (x u - x v)^2) = (m : ℝ)*(x u)^2 + ∑ v, (x v)^2 := by
    simp [sub_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hx]
  have total : (∑ u, ∑ v, (x u - x v)^2) = 2*(m : ℝ)*(∑ v, (x v)^2) := by
    simp only [row, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hv := pm_perm_offdiag m (fun u v => (x u - x v)^2) (by intro u; simp) i j hij
  rw [total] at hv
  have hm : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have hh : (m : ℝ) * (((m : ℝ)-1) * (∑ π : Equiv.Perm (Fin m), (x (π i) - x (π j))^2) -
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * (2 * ∑ v, (x v)^2)) = 0 := by
    linear_combination hv
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hm.ne')

theorem pm_perm_centered_rectangle (m n : ℕ) (H : Fin m → Fin n → ℝ)
    (hrow : ∀ a, ∑ b, H a b = 0) (hcol : ∀ b, ∑ a, H a b = 0)
    (i j : Fin m) (k l : Fin n) (hij : i ≠ j) (hkl : k ≠ l) :
    ((m : ℝ)-1) * ((n : ℝ)-1) *
      (∑ π : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin n),
        ((H (π i) (τ k) - H (π j) (τ k)) -
         (H (π i) (τ l) - H (π j) (τ l)))^2) =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (4 * ∑ a, ∑ b, (H a b)^2) := by
  let K (π : Equiv.Perm (Fin m)) (b : Fin n) := H (π i) b - H (π j) b
  let A : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let B : ℝ := Fintype.card (Equiv.Perm (Fin n))
  have s₁ (π : Equiv.Perm (Fin m)) : ((n : ℝ)-1) *
      (∑ τ : Equiv.Perm (Fin n), (K π (τ k) - K π (τ l))^2) =
      B * (2 * ∑ b, (K π b)^2) :=
    pm_perm_centered_edge n (K π) (by simp [K, Finset.sum_sub_distrib, hrow]) k l hkl
  have s₂ (b : Fin n) : ((m : ℝ)-1) * (∑ π : Equiv.Perm (Fin m), (K π b)^2) =
      A * (2 * ∑ a, (H a b)^2) :=
    pm_perm_centered_edge m (fun a => H a b) (hcol b) i j hij
  have h₁ : ((n : ℝ)-1) * (∑ π, ∑ τ : Equiv.Perm (Fin n), (K π (τ k) - K π (τ l))^2) =
      B * (2 * ∑ π, ∑ b, (K π b)^2) := by
    rw [Finset.mul_sum]
    simp_rw [s₁]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  have h₂ : ((m : ℝ)-1) * (∑ π, ∑ b, (K π b)^2) =
      A * (2 * ∑ a, ∑ b, (H a b)^2) := by
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    simp_rw [s₂]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    conv_lhs => arg 2; arg 2; rw [Finset.sum_comm]
  change ((m : ℝ)-1) * ((n : ℝ)-1) *
    (∑ π, ∑ τ : Equiv.Perm (Fin n), (K π (τ k) - K π (τ l))^2) =
    A * B * (4 * ∑ a, ∑ b, (H a b)^2)
  linear_combination ((m : ℝ)-1) * h₁ + (B*2) * h₂
```
