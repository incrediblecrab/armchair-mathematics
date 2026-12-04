```lean
namespace EquatorialDisk

noncomputable def J (R₀ : ℝ) (r : ℝ → ℝ) (t : ℝ) : ℝ := (R₀ / r t) ^ 2

noncomputable def Jrate (R₀ : ℝ) (r u : ℝ → ℝ) (t : ℝ) : ℝ :=
  -2 * R₀ ^ 2 * u t / r t ^ 3

theorem rim_first {r u : ℝ → ℝ} {R₀ t : ℝ}
    (hr : HasDerivAt r (u t) t) (hn : r t ≠ 0) :
    HasDerivAt (J R₀ r) (Jrate R₀ r u t) t := by
  unfold J Jrate
  convert (((hasDerivAt_const t R₀).div hr hn).pow 2) using 1 <;>
    first | rfl | (dsimp; field_simp [hn] <;> ring)

theorem rim_second {r u : ℝ → ℝ} {R₀ t Γ pr : ℝ}
    (hr : HasDerivAt r (u t) t) (hn : r t ≠ 0)
    (hu : HasDerivAt u (Γ ^ 2 / r t ^ 3 - pr) t) :
    HasDerivAt (Jrate R₀ r u)
      (J R₀ r t * (6 * (u t / r t) ^ 2 +
        2 * (r t ^ 3 * pr - Γ ^ 2) / r t ^ 4)) t := by
  unfold Jrate J
  convert ((hu.const_mul (-2 * R₀ ^ 2)).div (hr.pow 3) (pow_ne_zero 3 hn)) using 1 <;>
    first | rfl | (dsimp; field_simp [hn] <;> ring)

theorem area_first {A M : ℝ → ℝ} {A₀ t : ℝ}
    (hA : HasDerivAt A (-(M t)) t) (hn : A t ≠ 0) :
    HasDerivAt (fun s => A₀ / A s) (A₀ * M t / A t ^ 2) t := by
  convert (hasDerivAt_const t A₀).div hA hn using 1 <;>
    first | rfl | simp only [zero_mul, mul_neg, sub_neg_eq_add, zero_add]

theorem area_second {A M : ℝ → ℝ} {A₀ S H t : ℝ}
    (hA : HasDerivAt A (-(M t)) t) (hn : A t ≠ 0)
    (hM : HasDerivAt M (-2 * S - H) t) :
    HasDerivAt (fun s => A₀ * M s / A s ^ 2)
      ((A₀ / A t) * (-(H / A t) - 2 * (S / A t - (M t / A t) ^ 2))) t := by
  convert ((hM.const_mul A₀).div (hA.pow 2) (pow_ne_zero 2 hn)) using 1 <;>
    first | rfl | (dsimp; field_simp [hn] <;> ring)

theorem signed_work {j k D : ℝ → ℝ} {a b : ℝ}
    (hj : ContinuousOn j (uIcc a b)) (hD : ContinuousOn D (uIcc a b))
    (hk : ∀ t ∈ uIcc a b, HasDerivAt k (-(j t) * D t) t) :
    (∫ t in a..b, -2 * j t * k t * D t) = k b ^ 2 - k a ^ 2 := by
  have ck : ContinuousOn k (uIcc a b) :=
    fun t ht => (hk t ht).continuousAt.continuousWithinAt
  have c : ContinuousOn (fun t => -2 * j t * k t * D t) (uIcc a b) :=
    ((continuousOn_const.mul hj).mul ck).mul hD
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => k t ^ 2) _ c.intervalIntegrable
  intro t ht
  convert (hk t ht).pow 2 using 1 <;> first | rfl | (dsimp; ring)

theorem halving_work {r u D : ℝ → ℝ} {a b R₀ : ℝ}
    (half : r a = 2 * r b) (hb : r b ≠ 0)
    (cj : ContinuousOn (J R₀ r) (uIcc a b)) (cD : ContinuousOn D (uIcc a b))
    (hk : ∀ t ∈ uIcc a b,
      HasDerivAt (Jrate R₀ r u) (-(J R₀ r t) * D t) t) :
    (∫ t in a..b, -2 * J R₀ r t * Jrate R₀ r u t * D t) =
      4 * R₀ ^ 4 / r a ^ 8 *
        (256 * (r b * u b) ^ 2 - (r a * u a) ^ 2) := by
  rw [signed_work cj cD hk]
  unfold Jrate
  rw [half]
  field_simp [hb] <;> ring

theorem halving_pressure_sample {j k D : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (ha : 0 < j a) (half : j b = 4 * j a)
    (cj : ContinuousOn j (Icc a b)) (ck : ContinuousOn k (Icc a b))
    (pos : ∀ t ∈ Ioo a b, 0 < j t ∧ 0 < k t)
    (hj : ∀ t ∈ Ioo a b, HasDerivAt j (k t) t)
    (hk : ∀ t ∈ Ioo a b, HasDerivAt k (-(j t) * D t) t) :
    ∃ c ∈ Ioo a b, 15 * j a ^ 2 * (-(D c)) = k b ^ 2 - k a ^ 2 := by
  let z := (k b ^ 2 - k a ^ 2) / (15 * j a ^ 2)
  let F := fun t => k t ^ 2 - z * j t ^ 2
  have hz : z * (15 * j a ^ 2) = k b ^ 2 - k a ^ 2 :=
    div_mul_cancel₀ _ (by positivity)
  have he : F b - F a = 0 := by
    dsimp only [F]
    rw [half]
    linarith only [hz]
  have cF : ContinuousOn F (Icc a b) :=
    (ck.pow 2).sub (continuousOn_const.mul (cj.pow 2))
  have dF (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt F ((-2 * j t * k t) * (D t + z)) t := by
    convert ((hk t ht).pow 2).sub (((hj t ht).pow 2).const_mul z) using 1 <;>
      first | rfl | (dsimp [F]; ring)
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope F _ hab cF dF
  rw [he, zero_div] at h
  have hn : -2 * j c * k c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pos c hc).1.ne') (pos c hc).2.ne'
  have hc' := (mul_eq_zero.mp h).resolve_left hn
  have hz' : -(D c) = z := by linarith only [hc']
  exact ⟨c, hc, by rw [hz', mul_comm]; exact hz⟩

-- f and g are the radial and swirl speeds; s is the smooth extension of f/q.
theorem poisson_disk_flux {f g fr gr s d pr H : ℝ → ℝ} {R : ℝ}
    (hf : ∀ q ∈ uIcc 0 R, HasDerivAt f (fr q) q)
    (hg : ∀ q ∈ uIcc 0 R, HasDerivAt g (gr q) q)
    (hs : ∀ q ∈ uIcc 0 R, f q = q * s q)
    (hd : ∀ q ∈ uIcc 0 R, d q = -(fr q + s q))
    (hp : ∀ q ∈ uIcc 0 R, HasDerivAt (fun x => x * pr x)
      (-q * (H q + fr q ^ 2 + s q ^ 2 + d q ^ 2) + 2 * g q * gr q) q)
    (cH : ContinuousOn H (uIcc 0 R)) (cd : ContinuousOn d (uIcc 0 R))
    (hg₀ : g 0 = 0) :
    (∫ q in 0..R, q * (H q + 2 * d q ^ 2)) =
      f R ^ 2 + g R ^ 2 - R * pr R := by
  have hF (q : ℝ) (hq : q ∈ uIcc 0 R) :
      HasDerivAt (fun x => f x ^ 2 + g x ^ 2 - x * pr x)
        (q * (H q + 2 * d q ^ 2)) q := by
    convert (((hf q hq).pow 2).add ((hg q hq).pow 2)).sub (hp q hq) using 1 <;>
      first | rfl | (simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, hs q hq, hd q hq]; ring)
  have c : ContinuousOn (fun q => q * (H q + 2 * d q ^ 2)) (uIcc 0 R) :=
    continuousOn_id.mul (cH.add (continuousOn_const.mul (cd.pow 2)))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hF c.intervalIntegrable
  simpa [hg₀, hs 0 left_mem_uIcc] using he

end EquatorialDisk
```
