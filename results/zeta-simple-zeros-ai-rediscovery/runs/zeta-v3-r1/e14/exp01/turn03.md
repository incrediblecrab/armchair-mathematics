```lean
namespace ProductDivisorEnergy

private abbrev Quad := ℕ × ℕ × ℕ × ℕ
private abbrev Triple := Σ _ : ℕ, ℕ × ℕ

private def total (u : Quad) : ℕ := u.1 * u.2.1 * u.2.2.1 * u.2.2.2

private def decode (u : Quad) : Triple :=
  ⟨total u, u.1 * u.2.1, u.1 * u.2.2.1⟩

private theorem four_factors {n h k : ℕ} (hn : 0 < n) (hh : h ∣ n) (hk : k ∣ n) :
    ∃ u : Quad, decode u = ⟨n, h, k⟩ := by
  let a := Nat.gcd h k
  have ha : a ≠ 0 := by
    have H : a ∣ n := (Nat.gcd_dvd_left h k).trans hh
    intro hz
    rw [hz, zero_dvd_iff] at H
    omega
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_left h k
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_right h k
  obtain ⟨d, hd⟩ := Nat.lcm_dvd hh hk
  change h = a * b at hb
  change k = a * c at hc
  have hl : Nat.lcm h k = a*b*c := by
    apply mul_left_cancel₀ ha
    calc
      a * Nat.lcm h k = h*k := Nat.gcd_mul_lcm h k
      _ = (a*b)*(a*c) := congrArg₂ (· * ·) hb hc
      _ = _ := by ring
  refine ⟨(a,b,c,d), ?_⟩
  change (⟨a*b*c*d, a*b, a*c⟩ : Triple) = ⟨n,h,k⟩
  rw [← hl, ← hd, ← hb, ← hc]

private theorem box_mem {X : ℕ} {u : Quad} (hu : total u ∈ Finset.Icc 1 X) :
    u ∈ (Finset.Icc 1 X) ×ˢ ((Finset.Icc 1 X) ×ˢ ((Finset.Icc 1 X) ×ˢ Finset.Icc 1 X)) := by
  obtain ⟨a,b,c,d⟩ := u
  obtain ⟨hn, hX⟩ := Finset.mem_Icc.mp hu
  change 1 ≤ a*b*c*d at hn
  change a*b*c*d ≤ X at hX
  have part (x : ℕ) (hx : x ∣ a*b*c*d) : x ∈ Finset.Icc 1 X :=
    Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hx hn, (Nat.le_of_dvd hn hx).trans hX⟩
  simp only [Finset.mem_product]
  exact ⟨part a ⟨b*c*d, by ring⟩, part b ⟨a*c*d, by ring⟩,
    part c ⟨a*b*d, by ring⟩, part d ⟨a*b*c, by ring⟩⟩

private theorem product_mass {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → ℝ) (g : β → ℝ) :
    (∑ p ∈ s ×ˢ t, f p.1 * g p.2) = (∑ i ∈ s, f i) * ∑ j ∈ t, g j := by
  rw [Finset.sum_product, Finset.sum_mul_sum]

theorem squared_divisor_mass (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ)^2 / n) ≤
      (∑ n ∈ Finset.Icc 1 X, (n : ℝ)⁻¹)^4 := by
  classical
  let B := Finset.Icc 1 X
  let S : Finset Triple := B.sigma (fun n => n.divisors ×ˢ n.divisors)
  let box := B ×ˢ (B ×ˢ (B ×ˢ B))
  have lift (p : Triple) : ∃ u : Quad, p ∈ S → decode u = p ∧ u ∈ box := by
    obtain ⟨n,h,k⟩ := p
    by_cases hm : (⟨n,h,k⟩ : Triple) ∈ S
    · obtain ⟨hn, hpair⟩ := Finset.mem_sigma.mp hm
      obtain ⟨hh,hk⟩ := Finset.mem_product.mp hpair
      obtain ⟨u,hu⟩ := four_factors (Finset.mem_Icc.mp hn).1
        (Nat.mem_divisors.mp hh).1 (Nat.mem_divisors.mp hk).1
      have ht : total u = n := congrArg Sigma.fst hu
      exact ⟨u, fun _ => ⟨hu, box_mem (ht.symm ▸ hn)⟩⟩
    · exact ⟨(0,0,0,0), fun h' => (hm h').elim⟩
  choose F hF using lift
  let w := fun u : Quad => ((total u : ℕ) : ℝ)⁻¹
  have hbox : S.image F ⊆ box := by
    rintro _ hu
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    exact (hF p hp).2
  calc
    _ = ∑ p ∈ S, (p.1 : ℝ)⁻¹ := by
      simp [S, B, Finset.sum_sigma, Finset.card_product, nsmul_eq_mul, pow_two, div_eq_mul_inv]
    _ = ∑ p ∈ S, w (F p) := by
      apply Finset.sum_congr rfl
      intro p hp
      have ht : total (F p) = p.1 := congrArg Sigma.fst (hF p hp).1
      simp [w, ht]
    _ = ∑ u ∈ S.image F, w u := by
      rw [Finset.sum_image]
      intro p hp p' hp' he
      exact (hF p hp).1.symm.trans ((congrArg decode he).trans (hF p' hp').1)
    _ ≤ ∑ u ∈ box, w u :=
      Finset.sum_le_sum_of_subset_of_nonneg hbox (fun _ _ _ => by dsimp [w]; positivity)
    _ = _ := by
      let f := fun n : ℕ => (n : ℝ)⁻¹
      have hw (u : Quad) : w u = f u.1 * (f u.2.1 * (f u.2.2.1 * f u.2.2.2)) := by
        simp [w, total, f, mul_assoc, mul_comm, mul_left_comm]
      simp_rw [hw]
      dsimp only [box]
      rw [product_mass B (B ×ˢ (B ×ˢ B)) f (fun p => f p.1 * (f p.2.1 * f p.2.2)),
        product_mass B (B ×ˢ B) f (fun p => f p.1 * f p.2), product_mass B B f f]
      change _ = (∑ n ∈ B, f n)^4
      ring

end ProductDivisorEnergy
```
