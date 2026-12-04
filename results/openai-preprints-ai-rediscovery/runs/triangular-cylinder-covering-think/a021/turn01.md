```lean
namespace FacetSearch

private theorem slope_nonpos {a b : ℝ} (h : ∀ t : ℝ, 0 < t → t*a ≤ b) :
    a ≤ 0 := by
  by_contra! ha
  have H := h ((|b|+1)/a) (by positivity)
  rw [div_mul_cancel₀ _ ha.ne'] at H
  linarith [le_abs_self b]

private theorem escape_prices {m : ℕ} {S : Set (Fin m → ℝ)}
    (hC : Convex ℝ S) (hN : S.Nonempty)
    (hmiss : ∀ x ∈ S, ¬ ∀ i, 0 < x i) :
    ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧
      ∀ x ∈ S, (∑ i, w i * x i) ≤ 0 := by
  classical
  let U : Set (Fin m → ℝ) := {x | ∀ i, 0 < x i}
  let one : Fin m → ℝ := fun _ => 1
  let e (i j : Fin m) : ℝ := if i = j then 1 else 0
  have hone : one ∈ U := fun _ => zero_lt_one
  have hU : IsOpen U := by
    have he : U = ⋂ i : Fin m, {x : Fin m → ℝ | 0 < x i} := by
      ext x
      simp [U]
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hUC : Convex ℝ U := by
    intro x hx y hy a b ha hb hab i
    exact (convex_Ioi (0 : ℝ)) (hx i) (hy i) ha hb hab
  have hd : Disjoint U S := Set.disjoint_left.mpr fun x hx hs => hmiss x hs hx
  have hUN : U.Nonempty := ⟨one, hone⟩
  obtain ⟨f, r, hfr, hrs⟩ :
      ∃ (f : (Fin m → ℝ) →L[ℝ] ℝ) (r : ℝ),
        (∀ x ∈ U, f x < r) ∧ ∀ x ∈ S, r ≤ f x := by
    apply geometric_hahn_banach_open <;> assumption
  obtain ⟨z, hz⟩ := hN
  have hspos (s : Fin m → ℝ) (hs : s ∈ S) : 0 ≤ f s := by
    apply neg_nonpos.mp
    apply slope_nonpos (b := -f one)
    intro t ht
    have hu : t⁻¹ • one ∈ U := by
      intro i
      change 0 < t⁻¹ * 1
      positivity
    have H := (hfr _ hu).le.trans (hrs _ hs)
    rw [map_smul, smul_eq_mul] at H
    have H' := mul_le_mul_of_nonneg_left H ht.le
    rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at H'
    linarith only [H']
  have hei (i : Fin m) : f (e i) ≤ 0 := by
    apply slope_nonpos (b := r - f one)
    intro t ht
    have hu : one + t • e i ∈ U := by
      intro j
      change 0 < 1 + t * (if i = j then 1 else 0)
      split <;> simp <;> linarith
    have H := (hfr _ hu).le
    rw [map_add, map_smul, smul_eq_mul] at H
    linarith only [H]
  have hrepr (x : Fin m → ℝ) : f x = ∑ i, x i * f (e i) := by
    have he : (∑ i, x i • e i) = x := by
      funext j
      simp [Finset.sum_apply, Pi.smul_apply, e, smul_eq_mul, mul_ite]
    calc
      f x = f (∑ i, x i • e i) := congrArg f he.symm
      _ = _ := by simp [smul_eq_mul]
  have hstrict : ∃ i, f (e i) < 0 := by
    by_contra! hh
    have hzero (x : Fin m → ℝ) : f x = 0 := by
      rw [hrepr]
      exact Finset.sum_eq_zero fun i _ => by rw [le_antisymm (hei i) (hh i), mul_zero]
    have H := (hfr _ hone).trans_le (hrs _ hz)
    simpa only [hzero, lt_self_iff_false] using H
  obtain ⟨j, hj⟩ := hstrict
  refine ⟨fun i => -f (e i), fun i => neg_nonneg.mpr (hei i),
    ⟨j, neg_pos.mpr hj⟩, ?_⟩
  intro x hx
  calc
    (∑ i, -f (e i) * x i) = -f x := by
      rw [hrepr x, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 0 := neg_nonpos.mpr (hspos x hx)

/-- Exact whole-body coverage test for a polyhedral counterexample search.
Choose one potentially violated facet per cylinder. A nonzero nonnegative
price vector must make their total slack nonpositive at every body vertex.
The facet descriptions need only be valid inside the proposed body. -/
theorem polytope_cover_iff_facet_prices
    {n m : ℕ} (hn : 0 < n) (v : Fin n → Space) (c : Fin m → Cylinder)
    (d : Fin m → ℕ) (L : ∀ i, Fin (d i) → Space →ₗ[ℝ] ℝ)
    (b : ∀ i, Fin (d i) → ℝ)
    (hfac : ∀ i, ∀ x ∈ convexHull ℝ (Set.range v),
      x ∈ (c i).carrier ↔ ∀ j, L i j x ≤ b i j) :
    Covers (convexHull ℝ (Set.range v)) c ↔
      ∀ p : (i : Fin m) → Fin (d i),
        ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧
          ∀ k, (∑ i, w i * (L i (p i) (v k) - b i (p i))) ≤ 0 := by
  classical
  let K := convexHull ℝ (Set.range v)
  have hK : Convex ℝ K := convex_convexHull ℝ _
  have hv (k : Fin n) : v k ∈ K := subset_convexHull ℝ _ ⟨k, rfl⟩
  let g (p : (i : Fin m) → Fin (d i)) (x : Space) (i : Fin m) :=
    L i (p i) x - b i (p i)
  have hg (p : (i : Fin m) → Fin (d i)) (x y : Space) (a t : ℝ)
      (hat : a+t=1) : g p (a • x + t • y) = a • g p x + t • g p y := by
    funext i
    change L i (p i) (a • x + t • y) - b i (p i) =
      a * (L i (p i) x - b i (p i)) + t * (L i (p i) y - b i (p i))
    rw [map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    linear_combination b i (p i) * hat
  constructor
  · intro h p
    have hC : Convex ℝ (g p '' K) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a t ha ht hat
      exact ⟨_, hK hx hy ha ht hat, hg p x y a t hat⟩
    have hN : (g p '' K).Nonempty := ⟨_, ⟨_, hv ⟨0, hn⟩, rfl⟩⟩
    have hmiss : ∀ s ∈ g p '' K, ¬ ∀ i, 0 < s i := by
      rintro _ ⟨x, hx, rfl⟩ hall
      obtain ⟨i, hi⟩ := h x hx
      exact (not_lt_of_ge ((hfac i x hx).mp hi (p i))) (sub_pos.mp (hall i))
    obtain ⟨w, hw, hj, hbound⟩ := escape_prices hC hN hmiss
    exact ⟨w, hw, hj, fun k => hbound _ ⟨_, hv k, rfl⟩⟩
  · intro h x hx
    by_contra hnone
    have hfail (i : Fin m) : ∃ j, b i j < L i j x := by
      by_contra! hle
      exact hnone ⟨i, (hfac i x hx).mpr hle⟩
    choose p hp using hfail
    obtain ⟨w, hw, ⟨j, hj⟩, hverts⟩ := h p
    let H : Set Space := {z | (∑ i, w i * g p z i) ≤ 0}
    have hsub : K ⊆ H := by
      apply convexHull_min
      · rintro _ ⟨k, rfl⟩
        exact hverts k
      · intro y hy z hz a t ha ht hat
        change (∑ i, w i * g p (a • y + t • z) i) ≤ 0
        rw [hg p y z a t hat]
        change (∑ i, w i * (a * g p y i + t * g p z i)) ≤ 0
        calc
          _ = a * (∑ i, w i * g p y i) + t * (∑ i, w i * g p z i) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          _ ≤ 0 := add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hy)
            (mul_nonpos_of_nonneg_of_nonpos ht hz)
    have hpos (i : Fin m) : 0 < g p x i := sub_pos.mpr (hp i)
    have hsum : 0 < ∑ i, w i * g p x i :=
      Finset.sum_pos' (fun i _ => mul_nonneg (hw i) (hpos i).le)
        ⟨j, Finset.mem_univ _, mul_pos hj (hpos j)⟩
    exact (not_lt_of_ge (hsub hx)) hsum

end FacetSearch
```
