```lean
namespace SplitArrow

open Polynomial

theorem repeated_factors_dvd {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    (label : Fin n → J) (b : J → ℝ) (a : Fin (n + 1) → ℝ)
    (ha : Monotone a)
    (hlo : ∀ i : Fin n, a i.castSucc ≤ b (label i))
    (hhi : ∀ i : Fin n, b (label i) ≤ a i.succ) :
    (∏ j : J, (X - C (b j)) ^
      ((Finset.univ.filter (fun i : Fin n => label i = j)).card - 1)) ∣
      ∏ i : Fin (n + 1), (X - C (a i)) := by
  classical
  let S (j : J) := Finset.univ.filter (fun i : Fin n => label i = j)
  let F (i : Fin n) : Polynomial ℝ := X - C (a i.castSucc)
  have memS (j : J) (i : Fin n) : i ∈ S j ↔ label i = j := by simp [S]
  have per (j : J) :
      (X - C (b j)) ^ ((S j).card - 1) ∣ ∏ i ∈ S j, F i := by
    by_cases h : (S j).Nonempty
    · let k := (S j).min' h
      have hk : k ∈ S j := Finset.min'_mem _ _
      have same (i : Fin n) (hi : i ∈ (S j).erase k) : F i = X - C (b j) := by
        obtain ⟨hne, him⟩ := Finset.mem_erase.mp hi
        have hki : k < i := lt_of_le_of_ne (Finset.min'_le _ _ him) hne.symm
        have hstep : k.succ ≤ i.castSucc := by
          change k.val + 1 ≤ i.val
          exact hki
        have hleft : b j ≤ a k.succ := by
          simpa only [(memS j k).mp hk] using hhi k
        have hright : a i.castSucc ≤ b j := by
          simpa only [(memS j i).mp him] using hlo i
        have he := le_antisymm hright (hleft.trans (ha hstep))
        simp only [F, he]
      have hprod :
          (∏ i ∈ (S j).erase k, F i) = (X - C (b j)) ^ ((S j).card - 1) := calc
        _ = ∏ _i ∈ (S j).erase k, (X - C (b j)) := Finset.prod_congr rfl same
        _ = _ := by simp [Finset.card_erase_of_mem hk]
      rw [← hprod]
      refine ⟨F k, ?_⟩
      first | exact (Finset.prod_erase_mul _ _ hk).symm | exact?
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have regroup : (∏ j : J, ∏ i ∈ S j, F i) = ∏ i : Fin n, F i := by
    simp only [S, Finset.prod_filter]
    rw [Finset.prod_comm]
    simp
  rw [Fin.prod_univ_castSucc]
  apply dvd_mul_of_dvd_left
  change (∏ j : J, (X - C (b j)) ^ ((S j).card - 1)) ∣ ∏ i : Fin n, F i
  rw [← regroup]
  choose c hc using per
  refine ⟨∏ j, c j, ?_⟩
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => hc j

theorem monic_dvd_of_all_evaluations {ι : Type}
    (D p : Polynomial (MvPolynomial ι ℝ)) (hD : D.Monic)
    (h : ∀ x : ι → ℝ, D.map (MvPolynomial.eval x) ∣ p.map (MvPolynomial.eval x)) :
    D ∣ p := by
  have hz : p %ₘ D = 0 := by
    apply Polynomial.ext
    intro k
    apply MvPolynomial.funext_set (fun _ : ι => (Set.univ : Set ℝ))
      (fun _ => Set.infinite_univ)
    intro x _
    let f := MvPolynomial.eval x
    have hm : (p %ₘ D).map f = p.map f %ₘ D.map f := by
      first | exact Polynomial.map_modByMonic f hD | exact?
    have hd : (D.map f).Monic := hD.map f
    have hx : D.map f ∣ p.map f := h x
    have hr : p.map f %ₘ D.map f = 0 := by
      first | exact (Polynomial.modByMonic_eq_zero_iff_dvd hd).2 hx | exact?
    have he := congrArg (fun q : Polynomial ℝ => q.coeff k) (hm.trans hr)
    simpa only [f, Polynomial.coeff_map, Polynomial.coeff_zero, map_zero] using he
  first | exact (Polynomial.modByMonic_eq_zero_iff_dvd hD).1 hz | exact?

end SplitArrow
```
