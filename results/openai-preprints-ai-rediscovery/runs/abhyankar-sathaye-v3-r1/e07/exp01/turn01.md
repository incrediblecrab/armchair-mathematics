```lean
open scoped Polynomial

theorem chart_linear_dvd_iff
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R]
    [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (F : R) (a : A)
    (hind : Function.Injective ((Ideal.Quotient.mkₐ k (Ideal.span {F - b a})).comp b))
    (p : A[X]) :
    F - b a ∣ Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _) p ↔
      Polynomial.X - Polynomial.C a ∣ p := by
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  have hC (s : A) : E (Polynomial.C s) = b s := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have hL : E (Polynomial.X - Polynomial.C a) = F - b a := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have forward {u : A[X]} (hu : Polynomial.X - Polynomial.C a ∣ u) :
      F - b a ∣ E u := by
    obtain ⟨v, hv⟩ := hu
    exact ⟨E v, by rw [hv, map_mul, hL]⟩
  change F - b a ∣ E p ↔ _
  refine ⟨fun hp => ?_, forward⟩
  have hs : Polynomial.X - Polynomial.C a ∣ p - Polynomial.C (p.eval a) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    change (p - Polynomial.C (p.eval a)).eval a = 0
    simp
  have hc : F - b a ∣ b (p.eval a) := by
    simpa only [map_sub, hC, sub_sub_cancel] using dvd_sub hp (forward hs)
  let q := Ideal.Quotient.mkₐ k (Ideal.span {F - b a})
  have hz : (q.comp b) (p.eval a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hc)
  apply Polynomial.dvd_iff_isRoot.mpr
  change p.eval a = 0
  apply hind
  change (q.comp b) (p.eval a) = (q.comp b) 0
  rwa [map_zero]

theorem chart_cancel_linear_power
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R] [IsDomain R]
    [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (F : R) (a : A) (hn : F - b a ≠ 0)
    (hind : Function.Injective ((Ideal.Quotient.mkₐ k (Ideal.span {F - b a})).comp b))
    (m : ℕ) (r : R) (p : A[X])
    (hp : (F - b a)^m * r = Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _) p) :
    ∃ v : A[X], p = (Polynomial.X - Polynomial.C a)^m * v ∧
      r = Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _) v := by
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  have hL : E (Polynomial.X - Polynomial.C a) = F - b a := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  change (F - b a)^m * r = E p at hp
  induction m generalizing p with
  | zero => exact ⟨p, by simp, by simpa using hp⟩
  | succ m ih =>
    have hm : (F - b a) * ((F - b a)^m * r) = E p := by
      rwa [← mul_assoc, ← pow_succ']
    obtain ⟨u, hu⟩ := (chart_linear_dvd_iff b F a hind p).mp ⟨_, hm.symm⟩
    rw [hu, map_mul, hL] at hm
    obtain ⟨v, hv, hr⟩ := ih u (mul_left_cancel₀ hn hm)
    exact ⟨v, by rw [hu, hv, ← mul_assoc, ← pow_succ'], hr⟩
```
