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
    exact ρ.sum_comp (fun π => g (π u) (π v))
  have row (u v t : Fin m) (huv : u ≠ v) (hut : u ≠ t) : f u v = f u t := by
    simpa [Equiv.swap_apply_of_ne_of_ne huv hut] using (inv (Equiv.swap v t) u v).symm
  have exch (u v : Fin m) : f u v = f v u := by
    simpa using (inv (Equiv.swap u v) u v).symm
  have val (u v : Fin m) : f u v = f i j - (if v = u then f i j else 0) := by
    by_cases h : v = u
    · subst v; simp [f, hd]
    · rw [if_neg h, sub_zero]
      by_cases e : i = u
      · subst u; exact row i v j h.symm hij
      · exact (row u v i h.symm e.symm).trans ((exch u i).trans (row i u j e hij))
  have total : (∑ u, ∑ v, f u v) = (m : ℝ) * ((m : ℝ)-1) * f i j := by
    calc
      _ = ∑ u : Fin m, ∑ v : Fin m, (f i j - (if v = u then f i j else 0)) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => val u v
      _ = _ := by simp [Finset.sum_sub_distrib]; ring
  have mass (π : Equiv.Perm (Fin m)) : (∑ u, ∑ v, g (π u) (π v)) = ∑ u, ∑ v, g u v := by
    calc
      _ = ∑ u, ∑ v, g (π u) v := Finset.sum_congr rfl fun u _ => π.sum_comp (g (π u))
      _ = _ := π.sum_comp (fun t => ∑ v, g t v)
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
  dsimp only at hv
  rw [total] at hv
  have hm : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have hh : (m : ℝ) * (((m : ℝ)-1) * (∑ π : Equiv.Perm (Fin m), (x (π i) - x (π j))^2) -
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * (2 * ∑ v, (x v)^2)) = 0 := by
    linear_combination hv
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hm.ne')
```
