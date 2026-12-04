```lean
open MvPolynomial
open scoped Polynomial

private abbrev CubicChart := (ℂ[X])[X]

private noncomputable def rulingFactor (a : ℂ) : CubicChart :=
  Polynomial.X - Polynomial.C (Polynomial.C a * Polynomial.X)

private theorem ruling_three_dvd {R : Type*} [CommRing R] [IsDomain R]
    {a b c : R} (hab : b ≠ a) (hac : c ≠ a) (hbc : c ≠ b)
    (p : R[X]) (ha : p.eval a = 0) (hb : p.eval b = 0) (hc : p.eval c = 0) :
    (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C c) ∣ p := by
  obtain ⟨u, hu⟩ := Polynomial.dvd_iff_isRoot.mpr (show p.IsRoot a from ha)
  rw [hu, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hb hc
  have hub := (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr hab)
  have huc := (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr hac)
  obtain ⟨v, hv⟩ := Polynomial.dvd_iff_isRoot.mpr (show u.IsRoot b from hub)
  rw [hv, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at huc
  have hvc := (mul_eq_zero.mp huc).resolve_left (sub_ne_zero.mpr hbc)
  obtain ⟨w, hw⟩ := Polynomial.dvd_iff_isRoot.mpr (show v.IsRoot c from hvc)
  exact ⟨w, by rw [hu, hv, hw]; ring⟩

private theorem ruling_residue_constant {a b c : ℂ}
    (hab : b ≠ a) (hac : c ≠ a) (hbc : c ≠ b) (p q : CubicChart)
    (h : rulingFactor a * rulingFactor b * rulingFactor c ∣ p*q + 1) :
    ∃ k : ℂ, rulingFactor a * rulingFactor b * rulingFactor c ∣
      p - Polynomial.C (Polynomial.C k) := by
  let root (j : ℂ) := Polynomial.C j * (Polynomial.X : ℂ[X])
  let o := Polynomial.evalRingHom (0 : ℂ)
  let k := o (p.eval 0)
  have same (j : ℂ) : o (p.eval (root j)) = k := by
    change o (Polynomial.eval₂ (RingHom.id _) (root j) p) =
      o (Polynomial.eval₂ (RingHom.id _) 0 p)
    simp only [Polynomial.hom_eval₂, show o (root j) = 0 by simp [o, root], map_zero]
  let G := rulingFactor a * rulingFactor b * rulingFactor c
  have vanish (j : ℂ) (hj : G.eval (root j) = 0) :
      (p - Polynomial.C (Polynomial.C k)).eval (root j) = 0 := by
    obtain ⟨w, hw⟩ := h
    change p*q + 1 = G*w at hw
    have he := congrArg (Polynomial.eval (root j)) hw
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hj, zero_mul] at he
    have he' : p.eval (root j) * q.eval (root j) = -1 := by linear_combination he
    have hu : IsUnit (p.eval (root j) * q.eval (root j)) := he'.symm ▸ isUnit_one.neg
    obtain ⟨s, _, hs⟩ := Polynomial.isUnit_iff.mp (isUnit_of_mul_isUnit_left hu)
    have hsk : s = k := calc
      s = o (Polynomial.C s) := Polynomial.eval_C.symm
      _ = o (p.eval (root j)) := congrArg o hs
      _ = k := same j
    rw [Polynomial.eval_sub, Polynomial.eval_C, ← hs, hsk, sub_self]
  have distinct (i j : ℂ) (hij : i ≠ j) : root i ≠ root j := by
    intro hh
    exact hij (Polynomial.C_injective (mul_right_cancel₀ Polynomial.X_ne_zero hh))
  refine ⟨k, ruling_three_dvd (distinct _ _ hab) (distinct _ _ hac) (distinct _ _ hbc) _
    (vanish a ?_) (vanish b ?_) (vanish c ?_)⟩ <;> simp [G, rulingFactor, root]

-- Two parallel plane sections are each a reduced triple of concurrent lines.
-- This includes the affine Fermat cubic after changing and scaling the z coordinate.
theorem two_triple_line_sections_not_plane (a b c : ℂ)
    (hab : b ≠ a) (hac : c ≠ a) (hbc : c ≠ b)
    (H : MvPolynomial (Fin 3) ℂ) :
    ¬ QuotientIsPolynomialRing 3
      ((X 0 - C a * X 1) * (X 0 - C b * X 1) * (X 0 - C c * X 1) +
        X 2 * (X 2 - 1) * H) := by
  classical
  let R := MvPolynomial (Fin 3) ℂ
  let B := MvPolynomial (Fin 2) ℂ
  let x : R := X 0
  let y : R := X 1
  let z : R := X 2
  let L (k : ℂ) := x - C k * y
  let F := L a * L b * L c + z*(z-1)*H
  change ¬ QuotientIsPolynomialRing 3 F
  rintro ⟨e⟩
  let q : R →ₐ[ℂ] B := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have sur : Function.Surjective q := e.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ _)
  have ker (u v : R) : q u = q v ↔ F ∣ u-v := by
    change e (Ideal.Quotient.mk _ u) = e (Ideal.Quotient.mk _ v) ↔ _
    rw [e.injective.eq_iff, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have qF : q F = 0 := by
    rw [← map_zero q]
    exact (ker _ _).mpr (by simp)
  have pts (i w : ℂ) (hi : i = a ∨ i = b ∨ i = c) (hw : w = 0 ∨ w = 1) :
      ∃ p : B →ₐ[ℂ] ℂ, p (q x) = i ∧ p (q y) = 1 ∧ p (q z) = w := by
    let v : R →ₐ[ℂ] ℂ := aeval ![i,1,w]
    have vx : v x = i := aeval_X _ _
    have vy : v y = 1 := aeval_X _ _
    have vz : v z = w := aeval_X _ _
    have vl (k : ℂ) : v (L k) = i-k := by
      change v (x - C k * y) = _
      rw [map_sub, map_mul, vx, vy, mul_one]
      exact congrArg (i - ·) (v.commutes k)
    have vf : v F = 0 := by
      simp only [F, map_add, map_mul, vl, map_sub, map_one, vz]
      rcases hi with hi | hi | hi <;> rcases hw with hw | hw <;> rw [hi, hw] <;> ring
    have kills (r : R) (hr : r ∈ Ideal.span {F}) : v r = 0 := by
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hr
      rw [hs, map_mul, vf, zero_mul]
    let m := Ideal.Quotient.liftₐ (Ideal.span {F}) v kills
    let p := m.comp e.symm.toAlgHom
    have pq (r : R) : p (q r) = v r := by
      change m (e.symm (e (Ideal.Quotient.mk _ r))) = _
      rw [AlgEquiv.symm_apply_apply]
      exact DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp _ v kills) r
    exact ⟨p, (pq x).trans vx, (pq y).trans vy, (pq z).trans vz⟩
  obtain ⟨p₀, _, _, h₀⟩ := pts a 0 (Or.inl rfl) (Or.inl rfl)
  obtain ⟨p₁, _, _, h₁⟩ := pts a 1 (Or.inl rfl) (Or.inr rfl)
  have hnz : q z ≠ 0 := by intro h; rw [h, map_zero] at h₁; exact zero_ne_one h₁
  have hn : q z - 1 ≠ 0 := by
    intro h
    have hh := congrArg p₀ (sub_eq_zero.mp h)
    rw [h₀, map_one] at hh
    exact zero_ne_one hh
  have hnu : ¬ IsUnit (q z - 1) := by
    intro h
    have hh := h.map p₁
    rw [map_sub, h₁, map_one, sub_self] at hh
    exact not_isUnit_zero hh
  let A : R →ₐ[ℂ] CubicChart := aeval ![Polynomial.X, Polynomial.C Polynomial.X, 0]
  have ax : A x = Polynomial.X := aeval_X _ _
  have ay : A y = Polynomial.C Polynomial.X := aeval_X _ _
  have az : A z = 0 := aeval_X _ _
  have al (k : ℂ) : A (L k) = rulingFactor k := by
    change A (x - C k * y) = Polynomial.X - Polynomial.C (Polynomial.C k * Polynomial.X)
    rw [map_sub, map_mul, ax, ay, map_mul]
    rfl
  have af : A F = rulingFactor a * rulingFactor b * rulingFactor c := by
    simp only [F, map_add, map_mul, al, az, zero_mul, add_zero]
  let I := Ideal.span {q z}
  let Q := Ideal.Quotient.mkₐ ℂ I
  have Qz : Q (q z) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  let Y : ℂ[X] →ₐ[ℂ] B ⧸ I := Polynomial.aeval (Q (q y))
  let m := Polynomial.eval₂AlgHom Y (Q (q x)) (fun _ => Commute.all _ _)
  have ma : m.comp A = Q.comp q := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change m (A x) = Q (q x)
      rw [ax]
      simp [m, Polynomial.eval₂AlgHom_apply]
    · change m (A y) = Q (q y)
      rw [ay]
      simp [m, Y, Polynomial.eval₂AlgHom_apply]
    · change m (A z) = Q (q z)
      rw [az, map_zero, Qz]
  have back (r : R) : m (A r) = Q (q r) := DFunLike.congr_fun ma r
  have mG : m (rulingFactor a * rulingFactor b * rulingFactor c) = 0 := by
    rw [← af, back, qF, map_zero]
  have residue {r s : B} (hs : r*s = q z - 1) : ∃ k : ℂ, q z ∣ r - C k := by
    obtain ⟨u, rfl⟩ := sur r
    obtain ⟨v, rfl⟩ := sur s
    have h := map_dvd A ((ker (u*v) (z-1)).mp (by rwa [map_mul, map_sub, map_one]))
    have hh : rulingFactor a * rulingFactor b * rulingFactor c ∣ A u * A v + 1 := by
      simpa only [af, map_sub, map_one, map_mul, az, zero_sub, sub_neg_eq_add] using h
    obtain ⟨k, t, ht⟩ := ruling_residue_constant hab hac hbc (A u) (A v) hh
    have hm := congrArg m ht
    have hC : m (Polynomial.C (Polynomial.C k)) = Q (C k) :=
      (m.commutes k).trans (Q.commutes k).symm
    rw [map_sub, back, hC, map_mul, mG, zero_mul, sub_eq_zero] at hm
    exact ⟨k, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hm)⟩
  have cunit {r : B} (hr : r ≠ 0) {k : ℂ} (hk : r = C k) : IsUnit r := by
    have h : k ≠ 0 := fun h => hr (by rw [hk, h, map_zero])
    rw [hk]
    exact (isUnit_iff_ne_zero.mpr h).map C
  have hir : Irreducible (q z - 1) := by
    refine irreducible_iff.mpr ⟨hnu, ?_⟩
    intro r s hrs
    by_cases hus : IsUnit s
    · exact Or.inr hus
    apply Or.inl
    have hr : r ≠ 0 := fun h => hn (by rw [hrs, h, zero_mul])
    have hs : s ≠ 0 := fun h => hn (by rw [hrs, h, mul_zero])
    have hsd : s.totalDegree ≠ 0 := fun h => hus (cunit hs (totalDegree_eq_zero_iff_eq_C.mp h))
    obtain ⟨k, v, hv⟩ := residue hrs.symm
    by_cases he : r = C k
    · exact cunit hr he
    have hvn : v ≠ 0 := fun h => (sub_ne_zero.mpr he) (by rw [hv, h, mul_zero])
    have hj := totalDegree_sub r (C k)
    rw [hv, totalDegree_mul_of_isDomain hnz hvn, totalDegree_C, Nat.max_zero] at hj
    have hm := congrArg MvPolynomial.totalDegree hrs
    rw [totalDegree_mul_of_isDomain hr hs] at hm
    have ht := totalDegree_sub (q z) (1 : B)
    simp only [totalDegree_one, Nat.max_zero] at ht
    omega
  have not_dvd (i k : ℂ) (hi : i = a ∨ i = b ∨ i = c) (hik : i ≠ k) :
      ¬ q z - 1 ∣ q (L k) := by
    obtain ⟨p, px, py, pz⟩ := pts i 1 hi (Or.inr rfl)
    rintro ⟨t, ht⟩
    have he := congrArg p ht
    have pk : p (q (C k)) = k := (p.comp q).commutes k
    change p (q (x - C k*y)) = p ((q z - 1)*t) at he
    simp only [map_sub, map_mul, map_one, px, py, pz, pk, mul_one, sub_self, zero_mul] at he
    exact hik (sub_eq_zero.mp he)
  have hrel : q (L a) * q (L b) * q (L c) + q z * (q z - 1) * q H = 0 := by
    simpa only [F, map_add, map_mul, map_sub, map_one] using qF
  have hd : q z - 1 ∣ q (L a) * q (L b) * q (L c) :=
    ⟨-(q z * q H), by linear_combination hrel⟩
  rcases hir.prime.dvd_or_dvd hd with h | h
  · rcases hir.prime.dvd_or_dvd h with ha | hb
    · exact not_dvd b a (Or.inr (Or.inl rfl)) hab ha
    · exact not_dvd a b (Or.inl rfl) hab.symm hb
  · exact not_dvd a c (Or.inl rfl) hac.symm h
```
