```lean
namespace CylinderGraph

open Polynomial

private theorem reduce_den {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (f : R →+* S) (x : R) (hx : f x ≠ 0) (u : S)
    (i : ℕ) (r : R) (hr : f r = f x ^ i * u) :
    ∃ (j : ℕ) (s : R), f s = f x ^ j * u ∧ (j = 0 ∨ ¬ x ∣ s) := by
  induction i generalizing r with
  | zero => exact ⟨0, r, hr, Or.inl rfl⟩
  | succ i ih =>
    by_cases h : x ∣ r
    · obtain ⟨t, rfl⟩ := h
      apply ih t
      apply mul_left_cancel₀ hx
      calc
        f x * f t = f (x * t) := (map_mul f _ _).symm
        _ = f x ^ (i + 1) * u := hr
        _ = f x * (f x ^ i * u) := by rw [pow_succ]; ring
    · exact ⟨i + 1, r, hr, Or.inr h⟩

private theorem chart_irred {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (f : R →+* S) (hinj : Function.Injective f) (x : R) (hx : Prime x)
    (hclear : ∀ u : S, ∃ (i : ℕ) (r : R), f r = f x ^ i * u) :
    IsUnit (f x) ∨ Irreducible (f x) := by
  by_cases hunit : IsUnit (f x)
  · exact Or.inl hunit
  have hfx : f x ≠ 0 := fun h => hx.ne_zero (hinj (h.trans (map_zero f).symm))
  have push {r : R} {i : ℕ} {u : S} (hr : f r = f x ^ i * u)
      (hi : i = 0 ∨ ¬ x ∣ r) (hd : x ∣ r) : f x ∣ u := by
    obtain rfl := hi.resolve_right (fun hn => hn hd)
    have he : f r = u := by simpa using hr
    obtain ⟨t, ht⟩ := hd
    exact ⟨f t, by rw [← he, ht, map_mul]⟩
  have cancel {a b : S} (hab : f x = a * b) (ha : f x ∣ a) : IsUnit b := by
    obtain ⟨t, ht⟩ := ha
    have he : f x * 1 = f x * (b * t) := by
      calc
        _ = a * b := by simpa only [mul_one] using hab
        _ = _ := by rw [ht]; ring
    exact isUnit_iff_dvd_one.mpr ⟨t, mul_left_cancel₀ hfx he⟩
  right
  refine ⟨hunit, ?_⟩
  intro u v huv
  obtain ⟨i₀, r₀, hr₀⟩ := hclear u
  obtain ⟨j₀, s₀, hs₀⟩ := hclear v
  obtain ⟨i, r, hr, hi⟩ := reduce_den f x hfx u i₀ r₀ hr₀
  obtain ⟨j, s, hs, hj⟩ := reduce_den f x hfx v j₀ s₀ hs₀
  have hrs : x ∣ r * s := by
    refine ⟨x ^ i * x ^ j, hinj ?_⟩
    calc
      f (r * s) = (u * v) * (f x ^ i * f x ^ j) := by rw [map_mul, hr, hs]; ring
      _ = f (x * (x ^ i * x ^ j)) := by rw [← huv]; simp only [map_mul, map_pow]
  rcases hx.dvd_or_dvd hrs with h | h
  · exact Or.inr (cancel huv (push hr hi h))
  · exact Or.inl (cancel (huv.trans (mul_comm _ _)) (push hs hj h))

private theorem irred_const {S : Type*} [CommRing S] [IsDomain S]
    {u : S} (hu : Irreducible u) : Irreducible (Polynomial.C u) := by
  let ε : Polynomial S →+* S := Polynomial.constantCoeff
  have hε (s : S) : ε (Polynomial.C s) = s := Polynomial.coeff_C_zero
  refine ⟨fun h => hu.not_isUnit ?_, ?_⟩
  · simpa only [hε] using h.map ε
  · intro p q hpq
    have hn : (Polynomial.C u : Polynomial S) ≠ 0 := by simpa using hu.ne_zero
    have hp : p ≠ 0 := by
      intro hz
      exact hn (by simpa [hz] using hpq)
    have hq : q ≠ 0 := by
      intro hz
      exact hn (by simpa [hz] using hpq)
    have hd := congrArg Polynomial.natDegree hpq
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hp hq] at hd
    have ep : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have eq' : q = Polynomial.C (q.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hab : u = p.coeff 0 * q.coeff 0 := by
      apply Polynomial.C_injective
      rw [map_mul, ← ep, ← eq']
      exact hpq
    have hor : IsUnit (p.coeff 0) ∨ IsUnit (q.coeff 0) := by
      apply hu.isUnit_or_isUnit
      exact hab
    rw [ep, eq']
    exact hor.imp (fun h => h.map Polynomial.C) (fun h => h.map Polynomial.C)

private theorem primitive_center
    {R A : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid (Polynomial R)]
    [CommRing A] (e : Polynomial A ≃+* Polynomial R)
    (x F : R) (d : ℕ) (hx : Prime x)
    (hs : e Polynomial.X = Polynomial.C (x ^ (d + 1)) * Polynomial.X + Polynomial.C F) :
    (¬ x ∣ F) ∧
      ((Ideal.span {x, F} : Ideal R) = ⊤ ∨ (Ideal.span {x, F} : Ideal R).IsPrime) := by
  classical
  let ι : A →+* Polynomial R := e.toRingHom.comp Polynomial.C
  have hι : Function.Injective ι := e.injective.comp Polynomial.C_injective
  letI : IsDomain A := Function.Injective.isDomain ι hι
  let π : Polynomial R →+* A := Polynomial.constantCoeff.comp e.symm.toRingHom
  let f : R →+* A := π.comp Polynomial.C
  have hπι (a : A) : π (ι a) = a := by
    change (e.symm (e (Polynomial.C a))).coeff 0 = a
    rw [e.symm_apply_apply, Polynomial.coeff_C_zero]
  have hπ : Function.Surjective π := fun a => ⟨ι a, hπι a⟩
  have hπX : π (e Polynomial.X) = 0 := by
    change (e.symm (e Polynomial.X)).coeff 0 = 0
    rw [e.symm_apply_apply, Polynomial.coeff_X_zero]
  have hk (p : Polynomial R) :
      π p = 0 ↔ (Polynomial.C (x ^ (d + 1)) * Polynomial.X + Polynomial.C F) ∣ p := by
    rw [← hs]
    constructor
    · intro hz
      change (e.symm p).coeff 0 = 0 at hz
      have ht := Polynomial.X_dvd_sub_C (p := e.symm p)
      rw [hz, map_zero, sub_zero] at ht
      obtain ⟨q, hq⟩ := ht
      exact ⟨e q, by simpa using congrArg e hq⟩
    · rintro ⟨q, hq⟩
      rw [hq, map_mul, hπX, zero_mul]
  have hlin : (Polynomial.C (x ^ (d + 1)) * Polynomial.X : Polynomial R).natDegree = 1 := by
    rw [Polynomial.natDegree_mul (show Polynomial.C (x ^ (d + 1)) ≠ 0 by
      simpa using pow_ne_zero (d + 1) hx.ne_zero) Polynomial.X_ne_zero]
    simp
  have hdeg : (Polynomial.C (x ^ (d + 1)) * Polynomial.X + Polynomial.C F).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (show (Polynomial.C F).natDegree < (Polynomial.C (x ^ (d + 1)) * Polynomial.X).natDegree by
        simpa only [Polynomial.natDegree_C, hlin] using Nat.zero_lt_one), hlin]
  have hf0 (r : R) (hr : f r = 0) : r = 0 := by
    by_contra hn
    have hle := Polynomial.natDegree_le_of_dvd ((hk (Polynomial.C r)).mp hr)
      (show (Polynomial.C r : Polynomial R) ≠ 0 by simpa using hn)
    rw [hdeg, Polynomial.natDegree_C] at hle
    omega
  have hinj : Function.Injective f := by
    intro r t he
    apply sub_eq_zero.mp
    apply hf0
    rw [map_sub, he, sub_self]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    let T : Polynomial R := Polynomial.C (x ^ d) * Polynomial.X + Polynomial.C z
    have H : e Polynomial.X = Polynomial.C x * T := by
      rw [hs, hz]
      simp only [T, pow_succ, map_mul]
      ring
    have hfx : f x ≠ 0 := fun h => hx.ne_zero (hf0 _ h)
    have h := hπX
    rw [H, map_mul] at h
    obtain ⟨q, hq⟩ := (hk T).mp ((mul_eq_zero.mp h).resolve_left hfx)
    rw [← hs, H] at hq
    have hn : T ≠ 0 := by
      intro hz'
      rw [hz', mul_zero] at H
      exact Polynomial.X_ne_zero (e.injective (H.trans (map_zero e).symm))
    have he : T * 1 = T * (Polynomial.C x * q) := by
      calc
        T * 1 = T := mul_one _
        _ = Polynomial.C x * T * q := hq
        _ = _ := by ring
    have hv := congrArg (Polynomial.eval (0 : R)) (mul_left_cancel₀ hn he)
    have hu : IsUnit x := isUnit_iff_dvd_one.mpr ⟨q.eval 0, by simpa using hv⟩
    exact hx.2.1 hu
  have hrel : f (-F) = f x ^ (d + 1) * π Polynomial.X := by
    have he := (hk _).mpr (dvd_refl _)
    rw [map_add, map_mul] at he
    change f (x ^ (d + 1)) * π Polynomial.X + f F = 0 at he
    rw [map_pow] at he
    rw [map_neg]
    linear_combination -he
  have hclear (a : A) : ∃ (i : ℕ) (r : R), f r = f x ^ i * a := by
    obtain ⟨p, rfl⟩ := hπ a
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨i, r, hr⟩ := hp
      obtain ⟨j, t, ht⟩ := hq
      refine ⟨i + j, x ^ j * r + x ^ i * t, ?_⟩
      calc
        _ = f x ^ j * (f x ^ i * π p) + f x ^ i * (f x ^ j * π q) := by
          simp only [map_add, map_mul, map_pow, hr, ht]
        _ = _ := by rw [pow_add, map_add]; ring
    | monomial k r =>
      refine ⟨(d + 1) * k, r * (-F) ^ k, ?_⟩
      calc
        _ = f r * (f x ^ (d + 1) * π Polynomial.X) ^ k := by rw [map_mul, map_pow, hrel]
        _ = _ := by
          simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_pow, pow_mul]
          change f r * ((f x ^ (d + 1)) ^ k * π Polynomial.X ^ k) =
            (f x ^ (d + 1)) ^ k * (f r * π Polynomial.X ^ k)
          ring
  let I : Ideal R := Ideal.span {x, F}
  change I = ⊤ ∨ I.IsPrime
  have hxI : x ∈ I := Ideal.subset_span (by simp)
  have hFI : F ∈ I := Ideal.subset_span (by simp)
  have hdivF : f x ∣ f F := by
    refine ⟨-(f x ^ d * π Polynomial.X), ?_⟩
    rw [map_neg, pow_succ] at hrel
    linear_combination -hrel
  have hle : I ≤ Ideal.comap f (Ideal.span {f x}) := by
    apply Ideal.span_le.mpr
    intro r hr
    change f r ∈ Ideal.span {f x}
    apply Ideal.mem_span_singleton.mpr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact dvd_refl _
    · exact hdivF
  have hmem (r : R) : r ∈ I ↔ f x ∣ f r := by
    constructor
    · exact fun h => Ideal.mem_span_singleton.mp (hle h)
    · rintro ⟨a, ha⟩
      obtain ⟨p, rfl⟩ := hπ a
      have ht : π (Polynomial.C r - Polynomial.C x * p) = 0 := by
        rw [map_sub, map_mul]
        exact sub_eq_zero.mpr ha
      obtain ⟨q, hq⟩ := (hk _).mp ht
      have he := congrArg (Polynomial.eval (0 : R)) hq
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_X, mul_zero, zero_add] at he
      have hh : r = p.eval 0 * x + q.eval 0 * F := by linear_combination he
      rw [hh]
      exact I.add_mem (I.mul_mem_left _ hxI) (I.mul_mem_left _ hFI)
  by_cases htop : I = ⊤
  · exact Or.inl htop
  right
  refine ⟨htop, ?_⟩
  intro a b hab
  have hd := (hmem _).mp hab
  rw [map_mul] at hd
  rcases chart_irred f hinj x hx hclear with hu | hi
  · exact Or.inl ((hmem _).mpr ((isUnit_iff_dvd_one.mp hu).trans (one_dvd _)))
  · have hC := irred_const hi
    have heC : Irreducible (e (Polynomial.C (f x))) :=
      (MulEquiv.irreducible_iff e).mpr hC
    have hpι : Prime (ι (f x)) := heC.prime
    have hιd : ι (f x) ∣ ι (f a) * ι (f b) := by
      rw [← map_mul]
      exact map_dvd ι hd
    have back {s t : A} (h : ι s ∣ ι t) : s ∣ t := by
      simpa only [hπι] using map_dvd π h
    exact (hpι.dvd_or_dvd hιd).imp
      (fun h => (hmem _).mpr (back h)) (fun h => (hmem _).mpr (back h))

/-- For a cylinder slice `a^(d+1) Y + F(Z)`, a single root of `F` over
`B/(a)` forces the scheme-theoretic graph-center equality in `B[Z]`. -/
theorem graph_center_of_residual_root
    {A B : Type*} [CommRing A] [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid (Polynomial (Polynomial B))]
    (e : Polynomial A ≃+* Polynomial (Polynomial B))
    (a u : B) (F : Polynomial B) (d : ℕ) (ha : Prime (Polynomial.C a))
    (hs : e Polynomial.X =
      Polynomial.C ((Polynomial.C a) ^ (d + 1)) * Polynomial.X + Polynomial.C F)
    (hroot : a ∣ F.eval u) :
    (Ideal.span {Polynomial.C a, F} : Ideal (Polynomial B)) =
      Ideal.span {Polynomial.C a, Polynomial.X - Polynomial.C u} := by
  classical
  let b : Polynomial B := Polynomial.C a
  let L : Polynomial B := Polynomial.X - Polynomial.C u
  let I : Ideal (Polynomial B) := Ideal.span {b, F}
  let J : Ideal (Polynomial B) := Ideal.span {b, L}
  change I = J
  obtain ⟨hn, hc⟩ := primitive_center e b F d ha hs
  obtain ⟨t, ht⟩ := hroot
  have hz : (F - Polynomial.C (F.eval u)).IsRoot u := by
    change (F - Polynomial.C (F.eval u)).eval u = 0
    simp
  have hd : L ∣ F - Polynomial.C (F.eval u) := by
    first | exact Polynomial.dvd_iff_isRoot.mpr hz | exact?
  obtain ⟨Q, hQ⟩ := hd
  have hshape : F = L * Q + b * Polynomial.C t := by
    rw [ht, map_mul] at hQ
    dsimp only [b]
    linear_combination hQ
  have hbI : b ∈ I := Ideal.subset_span (by simp)
  have hFI : F ∈ I := Ideal.subset_span (by simp)
  have hbJ : b ∈ J := Ideal.subset_span (by simp)
  have hLJ : L ∈ J := Ideal.subset_span (by simp)
  have hFJ : F ∈ J := by
    rw [hshape, mul_comm L Q, mul_comm b (Polynomial.C t)]
    exact J.add_mem (J.mul_mem_left _ hLJ) (J.mul_mem_left _ hbJ)
  have hLI : L ∈ I := by
    change I = ⊤ ∨ I.IsPrime at hc
    rcases hc with htop | hp
    · simp [htop]
    have hprod : L * Q ∈ I := by
      have he : L * Q = F - Polynomial.C t * b := by linear_combination -hshape
      rw [he]
      exact I.sub_mem hFI (I.mul_mem_left _ hbI)
    rcases hp.mem_or_mem hprod with hl | hq
    · exact hl
    have hcombo : ∃ r s : Polynomial B, Q = b * r + F * s := by
      first
      | obtain ⟨r, s, he⟩ := Ideal.mem_span_pair.mp hq
        exact ⟨r, s, by first | linear_combination he | linear_combination -he⟩
      | have hsup : I = Ideal.span {b} ⊔ Ideal.span {F} := by
          dsimp only [I]
          rw [← Ideal.span_union] <;> simp
        rw [hsup] at hq
        obtain ⟨r, hr, s, hs', he⟩ := Submodule.mem_sup.mp hq
        obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton.mp hr
        obtain ⟨s', hs''⟩ := Ideal.mem_span_singleton.mp hs'
        exact ⟨r', s', by rw [← he, hr', hs'']⟩
    obtain ⟨r, s, hrs⟩ := hcombo
    have hnotQ : ¬ b ∣ Q := by
      rintro ⟨k, hk⟩
      apply hn
      exact ⟨L * k + Polynomial.C t, by rw [hshape, hk]; ring⟩
    have hdiv : b ∣ Q * (1 - L * s) := by
      refine ⟨r + Polynomial.C t * s, ?_⟩
      linear_combination hrs + s * hshape
    obtain ⟨k, hk⟩ := (ha.dvd_or_dvd hdiv).resolve_left hnotQ
    have hev := congrArg (Polynomial.eval u) hk
    have hu : IsUnit a := isUnit_iff_dvd_one.mpr ⟨k.eval u, by simpa [L, b] using hev⟩
    exact False.elim (ha.2.1 (hu.map Polynomial.C))
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'
    rcases hz' with rfl | rfl
    · exact hbJ
    · exact hFJ
  · apply Ideal.span_le.mpr
    intro z hz'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'
    rcases hz' with rfl | rfl
    · exact hbI
    · exact hLI

end CylinderGraph
```
