```lean
namespace CosetProducts

open _root_.Problem.Problem
attribute [local instance] Classical.propDecidable

variable {G I V : Type} [Group G] [Fintype G] [MulAction G V]

noncomputable def stabilizerSize (G : Type) [Group G] [Fintype G]
    {V : Type} [MulAction G V] (v : V) : ℤ :=
  ∑ g : G, if g • v = v then 1 else 0

theorem stabilizer_pos (v : V) : 0 < stabilizerSize G v :=
  Finset.sum_pos' (fun g _ => by split <;> decide)
    ⟨1, Finset.mem_univ _, by simp⟩

theorem sum_over_coset [Fintype V] (lab : V → I) (rep : I → V)
    (fixedLab : ∀ (g : G) (v : V), lab (g • v) = lab v)
    (repLab : ∀ i, lab (rep i) = i)
    (orbit : ∀ v, ∃ g : G, g • rep (lab v) = v)
    (j : I) (f : V → ℤ) :
    (∑ g : G, f (g • rep j)) =
      stabilizerSize G (rep j) * ∑ v, if lab v = j then f v else 0 := by
  let c (v : V) := ∑ k : G, if k • rep j = v then (1 : ℤ) else 0
  have move (g : G) (v : V) : c (g • v) = c v := by
    let e : G ≃ G := ⟨fun k => g*k, fun k => g⁻¹*k,
      fun k => by simp [← mul_assoc], fun k => by simp [← mul_assoc]⟩
    have equiv (k : G) : (g*k) • rep j = g • v ↔ k • rep j = v := by
      rw [mul_smul]
      constructor
      · intro h
        simpa using congrArg (fun z : V => g⁻¹ • z) h
      · exact congrArg (fun z : V => g • z)
    calc
      _ = ∑ k : G, if (g*k) • rep j = g • v then (1 : ℤ) else 0 :=
        (e.sum_comp (fun k : G => if k • rep j = g • v then (1 : ℤ) else 0)).symm
      _ = c v := by simp only [equiv, c]
  have entry (v : V) : c v = if lab v = j then stabilizerSize G (rep j) else 0 := by
    by_cases h : lab v = j
    · obtain ⟨g, hg⟩ := orbit v
      rw [h] at hg
      rw [if_pos h, ← hg, move]
      rfl
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro g _
      apply if_neg
      intro he
      exact h ((congrArg lab he).symm.trans ((fixedLab g _).trans (repLab j)))
  calc
    _ = ∑ g : G, ∑ v : V, (if g • rep j = v then (1 : ℤ) else 0) * f v := by
      exact Finset.sum_congr rfl fun g _ => by simp [ite_mul]
    _ = ∑ v, c v * f v := by
      rw [Finset.sum_comm]
      simp only [c, Finset.sum_mul]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [entry]
      by_cases h : lab v = j <;> simp [h]

noncomputable def arcs (r : V → V → Prop) (rep : I → V) (i j : I) : Finset G :=
  Finset.univ.filter fun g => r (rep i) (g • rep j)

noncomputable def products (A : I → I → Finset G) (i j : I) : Finset G :=
  Finset.univ.filter fun g =>
    g ∈ A i j ∨ ∃ (k : I) (a b : G), a ∈ A i k ∧ b ∈ A k j ∧ a*b = g

theorem mem_products (r : V → V → Prop) (rep : I → V)
    (aut : ∀ (g : G) (v w : V), r (g • v) (g • w) ↔ r v w)
    (cover : ∀ v, ∃ (k : I) (a : G), a • rep k = v)
    (i j : I) (g : G) :
    g ∈ products (arcs (G := G) r rep) i j ↔
      r (rep i) (g • rep j) ∨ ∃ v, r (rep i) v ∧ r v (g • rep j) := by
  simp only [products, arcs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨k, a, b, ha, hb, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a • rep k, ha, by simpa [mul_smul] using (aut a _ _).mpr hb⟩
  · rintro (h | ⟨v, h₁, h₂⟩)
    · exact Or.inl h
    · obtain ⟨k, a, rfl⟩ := cover v
      refine Or.inr ⟨k, a, a⁻¹*g, h₁, (aut a _ _).mp ?_, by simp [← mul_assoc]⟩
      simpa [mul_smul] using h₂

theorem scaled_column [Fintype V] (r : V → V → Prop) (hr : IsOriented r)
    (lab : V → I) (rep : I → V)
    (aut : ∀ (g : G) (v w : V), r (g • v) (g • w) ↔ r v w)
    (fixedLab : ∀ (g : G) (v : V), lab (g • v) = lab v)
    (repLab : ∀ i, lab (rep i) = i)
    (orbit : ∀ v, ∃ g : G, g • rep (lab v) = v)
    (i j : I) :
    let A := arcs (G := G) r rep
    2 * ((A i j).card : ℤ) - (products A i j).card =
      stabilizerSize G (rep j) *
        ∑ v, if lab v = j then signedNeighbor r (rep i) v else 0 := by
  classical
  let A := arcs (G := G) r rep
  have cover (v : V) : ∃ (k : I) (a : G), a • rep k = v := by
    obtain ⟨a, ha⟩ := orbit v
    exact ⟨lab v, a, ha⟩
  have count (s : Finset G) : (∑ g : G, if g ∈ s then (1 : ℤ) else 0) = s.card := by
    have e : Finset.univ.filter (fun g => g ∈ s) = s := by ext; simp
    simp only [← Finset.sum_filter, e, Finset.sum_const, nsmul_eq_mul, mul_one]
  have term (g : G) : signedNeighbor r (rep i) (g • rep j) =
      2 * (if g ∈ A i j then (1 : ℤ) else 0) -
        (if g ∈ products A i j then 1 else 0) := by
    have ha : g ∈ A i j ↔ r (rep i) (g • rep j) := by simp [A, arcs]
    have ht : g ∈ products A i j ↔ r (rep i) (g • rep j) ∨
        ∃ v, r (rep i) v ∧ r v (g • rep j) := mem_products r rep aut cover i j g
    by_cases he : r (rep i) (g • rep j)
    · simp [ha.mpr he, ht.mpr (Or.inl he), he, signedNeighbor, firstNeighbors,
        secondNeighbors]
    · have hna : g ∉ A i j := fun h => he (ha.mp h)
      by_cases hp : ∃ v, r (rep i) v ∧ r v (g • rep j)
      · have hn : g • rep j ≠ rep i := by
          intro h
          obtain ⟨v, hv, hv'⟩ := hp
          exact hr.asymmetric hv (h ▸ hv')
        simp [hna, ht.mpr (Or.inr hp), he, hp, hn, signedNeighbor, firstNeighbors,
          secondNeighbors]
      · have hnt : g ∉ products A i j := fun h => (ht.mp h).elim he hp
        simp [hna, hnt, he, hp, signedNeighbor, firstNeighbors, secondNeighbors]
  change 2 * ((A i j).card : ℤ) - (products A i j).card = _
  calc
    _ = ∑ g : G, signedNeighbor r (rep i) (g • rep j) := by
      simp only [term, Finset.sum_sub_distrib, ← Finset.mul_sum, count]
    _ = _ := sum_over_coset lab rep fixedLab repLab orbit j (signedNeighbor r (rep i))

theorem rescale_strict_iff [Fintype I] (D Q : I → I → ℤ) (s : I → ℤ)
    (hs : ∀ j, 0 < s j) (hD : ∀ i j, D i j = s j * Q i j) :
    (∃ x : I → ℤ, (∀ j, 0 < x j) ∧ ∀ i, 0 < ∑ j, D i j * x j) ↔
    (∃ x : I → ℤ, (∀ j, 0 < x j) ∧ ∀ i, 0 < ∑ j, Q i j * x j) := by
  classical
  constructor
  · rintro ⟨x, hx, hg⟩
    refine ⟨fun j => s j * x j, fun j => mul_pos (hs j) (hx j), fun i => ?_⟩
    calc
      0 < ∑ j, D i j * x j := hg i
      _ = _ := Finset.sum_congr rfl fun j _ => by rw [hD i j]; ring
  · rintro ⟨x, hx, hg⟩
    let c (j : I) := ∏ k ∈ (Finset.univ : Finset I).erase j, s k
    have hc (j : I) : 0 < c j := Finset.prod_pos fun k _ => hs k
    have comb (j : I) : c j * s j = ∏ k, s k :=
      Finset.prod_erase_mul Finset.univ s (Finset.mem_univ j)
    refine ⟨fun j => c j * x j, fun j => mul_pos (hc j) (hx j), fun i => ?_⟩
    calc
      0 < (∏ k, s k) * (∑ j, Q i j * x j) :=
        mul_pos (Finset.prod_pos fun k _ => hs k) (hg i)
      _ = ∑ j, D i j * (c j * x j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hD i j, ← comb j]
        ring

end CosetProducts
```
