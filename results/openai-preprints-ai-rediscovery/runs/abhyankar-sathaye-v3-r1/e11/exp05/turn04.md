```lean
open scoped Polynomial

section SliceSlope

variable {B R : Type*} [CommRing B] [IsDomain B] [CharZero B] [Algebra ℂ B]
  [CommRing R] [Algebra ℂ R]

def sliceResidueIdeal (D : Derivation ℂ R R) (π : R →ₐ[ℂ] B[X])
    (b : B →ₐ[ℂ] R) (hπb : ∀ a, π (b a) = Polynomial.C a)
    (hDb : ∀ a, D (b a) = 0) : Ideal B where
  carrier := {a | ∃ s : R, D (D s) = 0 ∧ π (D s) = Polynomial.C a}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro a d ⟨s, hs, es⟩ ⟨t, ht, et⟩
    exact ⟨s + t, by simp [hs, ht], by simp [es, et]⟩
  smul_mem' := by
    rintro a d ⟨s, hs, es⟩
    have hm (r : R) : D (b a * r) = b a * D r := by
      simp [Derivation.leibniz, hDb, smul_eq_mul]
    exact ⟨b a * s, by simp [hm, hs], by simp [hm, hπb, es, smul_eq_mul]⟩

theorem slice_const_of_derivative (p : B[X]) (h : p.derivative = 0) :
    p = Polynomial.C (p.coeff 0) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have he := congrArg (fun q : B[X] => q.coeff n) h
    have hm : p.coeff (n+1) * ((n+1 : ℕ) : B) = 0 := by
      simpa [Polynomial.coeff_derivative, mul_comm] using he
    have hn : ((n+1 : ℕ) : B) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    simpa using (mul_eq_zero.mp hm).resolve_right hn

variable (D : Derivation ℂ R R) (π : R →ₐ[ℂ] B[X]) (b : B →ₐ[ℂ] R)
  (hπb : ∀ a, π (b a) = Polynomial.C a) (hDb : ∀ a, D (b a) = 0)
  {c : B} (hred : ∀ s, π (D s) = Polynomial.C c * (π s).derivative)

include hred

theorem slice_slope_iff (hc : c ≠ 0) (a : B) :
    c * a ∈ sliceResidueIdeal D π b hπb hDb ↔
      ∃ s : R, D (D s) = 0 ∧ π s = Polynomial.C a * Polynomial.X := by
  let L : B[X] := Polynomial.C a * Polynomial.X
  have hL : L.derivative = Polynomial.C a := by simp [L, Polynomial.derivative_mul]
  constructor
  · rintro ⟨s, hs, he⟩
    have hd : (π s).derivative = Polynomial.C a := by
      apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hc)
      calc
        _ = π (D s) := (hred s).symm
        _ = Polynomial.C (c * a) := he
        _ = _ := map_mul Polynomial.C c a
    let p := π s - L
    have hp : p.derivative = 0 := by
      rw [show p = π s - L from rfl, Polynomial.derivative_sub, hd, hL, sub_self]
    have heq := slice_const_of_derivative p hp
    change π s - L = Polynomial.C (p.coeff 0) at heq
    refine ⟨s - b (p.coeff 0), by simp [hDb, hs], ?_⟩
    change π (s - b (p.coeff 0)) = L
    rw [map_sub, hπb, ← heq, sub_sub_cancel]
  · rintro ⟨s, hs, he⟩
    change π s = L at he
    exact ⟨s, hs, by rw [hred, he, hL, map_mul]⟩

theorem slice_top_iff_prescribed (hc : IsUnit c) :
    sliceResidueIdeal D π b hπb hDb = ⊤ ↔
      ∃ s : R, D (D s) = 0 ∧ π s = Polynomial.X := by
  let I := sliceResidueIdeal D π b hπb hDb
  have h : c ∈ I ↔ ∃ s : R, D (D s) = 0 ∧ π s = Polynomial.X := by
    simpa only [mul_one, map_one, one_mul, I] using
      slice_slope_iff D π b hπb hDb hred hc.ne_zero 1
  change I = ⊤ ↔ _
  constructor
  · intro ht
    apply h.mp
    rw [ht]
    exact Submodule.mem_top
  · intro hs
    have hle : Ideal.span {c} ≤ I := by
      apply Ideal.span_le.mpr
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact h.mpr hs
    rw [Ideal.span_singleton_eq_top.mpr hc] at hle
    exact top_unique hle

theorem slice_patch_coprime (hc : IsUnit c) {p q : B}
    (hp : p ∈ sliceResidueIdeal D π b hπb hDb)
    (hq : q ∈ sliceResidueIdeal D π b hπb hDb) (hpq : IsCoprime p q) :
    ∃ s : R, D (D s) = 0 ∧ π s = Polynomial.X := by
  let I := sliceResidueIdeal D π b hπb hDb
  obtain ⟨u, v, huv⟩ := hpq
  have hone : (1 : B) ∈ I := huv ▸ I.add_mem (I.mul_mem_left u hp) (I.mul_mem_left v hq)
  apply (slice_top_iff_prescribed D π b hπb hDb hred hc).mp
  apply top_unique
  intro t _
  simpa only [mul_one] using I.mul_mem_left t hone

theorem slice_obstruction [IsDomain R] (hc : c ≠ 0) (F v e : R) (hn : F ≠ 0)
    (hDF : D F = 0) (hker : ∀ r, π r = 0 ↔ F ∣ r)
    (hv : π v = Polynomial.X) (he : D (D v) = F * e) (a : B) :
    c * a ∈ sliceResidueIdeal D π b hπb hDb ↔ ∃ t : R, D (D t) = b a * e := by
  rw [slice_slope_iff D π b hπb hDb hred hc]
  have pull (u : R) (hu : D u = 0) (w : R) : D (u * w) = u * D w := by
    simp [Derivation.leibniz, smul_eq_mul, hu]
  have hz : π F = 0 := (hker F).mpr dvd_rfl
  constructor
  · rintro ⟨s, hs, hπs⟩
    obtain ⟨t, ht⟩ := (hker (b a * v - s)).mp (by rw [map_sub, map_mul, hπb, hv, hπs, sub_self])
    have h := congrArg (fun w : R => D (D w)) ht
    change D (D (b a * v - s)) = D (D (F * t)) at h
    rw [map_sub, map_sub, pull _ (hDb a), pull _ (hDb a), hs, sub_zero,
      pull _ hDF, pull _ hDF, he] at h
    exact ⟨t, mul_left_cancel₀ hn (h.symm.trans (mul_left_comm _ _ _))⟩
  · rintro ⟨t, ht⟩
    refine ⟨b a * v - F * t, ?_, ?_⟩
    · rw [map_sub, map_sub, pull _ (hDb a), pull _ (hDb a), pull _ hDF, pull _ hDF, he, ht]
      ring
    · rw [map_sub, map_mul, map_mul, hz, zero_mul, sub_zero, hπb, hv]

end SliceSlope
```
