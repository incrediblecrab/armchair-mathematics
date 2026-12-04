```lean
namespace SixfoldOffVertex

open MvPolynomial

private abbrev S (R : Type*) [CommRing R] := MvPolynomial (Fin 3) R

variable {R : Type*} [CommRing R]

private abbrev u₀ : S R := X 0
private abbrev v₀ : S R := X 1
private abbrev t₀ : S R := X 2

private noncomputable def sub3 (u v t : S R) : S R →ₐ[R] S R :=
  aeval ![u, v, t]

private theorem su (u v t : S R) : sub3 u v t u₀ = u := by
  simp [sub3, u₀]

private theorem sv (u v t : S R) : sub3 u v t v₀ = v := by
  simp [sub3, v₀]

private theorem st (u v t : S R) : sub3 u v t t₀ = t := by
  simp [sub3, t₀]

private theorem sc (u v t : S R) (c : R) : sub3 u v t (C c) = C c :=
  (sub3 u v t).commutes c

private theorem comp3 (f g : S R →ₐ[R] S R)
    (hu : f (g u₀) = u₀) (hv : f (g v₀) = v₀) (ht : f (g t₀) = t₀) :
    f.comp g = AlgHom.id R (S R) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact hu
  · exact hv
  · exact ht

set_option maxHeartbeats 2000000 in
private theorem square_chart (p s k : R) :
    ∃ E : S R ≃ₐ[R] S R,
      E t₀ = C p * u₀ + C s ^ 2 * v₀ - t₀ - C s * C k * t₀ ^ 2 := by
  let J (v t : S R) := C s * v - C k * t ^ 2
  -- This involution fixes J; translating its last output by p*u gives the chart.
  let V (v t : S R) := v + C k * J v t * (C s * J v t - (t + t))
  let T (v t : S R) := C s * J v t - t
  let t₁ : S R := t₀ - C p * u₀
  let f := sub3 u₀ (V v₀ t₀) (T v₀ t₀ + C p * u₀)
  let g := sub3 u₀ (V v₀ t₁) (T v₀ t₁)
  have hfg : f.comp g = AlgHom.id R (S R) := by
    apply comp3 <;>
      simp only [f, g, t₁, V, T, J, map_add, map_mul, map_sub, map_pow, su, sv, st, sc] <;>
      ring
  have hgf : g.comp f = AlgHom.id R (S R) := by
    apply comp3 <;>
      simp only [f, g, t₁, V, T, J, map_add, map_mul, map_sub, map_pow, su, sv, st, sc] <;>
      ring
  refine ⟨AlgEquiv.ofAlgHom f g hfg hgf, ?_⟩
  change f t₀ = _
  rw [show f t₀ = T v₀ t₀ + C p * u₀ from st _ _ _]
  dsimp only [T, J]
  ring

private theorem prepared (a b r p s j k l m d o δ : R)
    (hi : δ * (l * o - m * d) = 1)
    (ha : a = p * l + s ^ 2 * d) (hb : b = p * m + s ^ 2 * o)
    (hr : r = p * j + s * k) :
    ∃ E : S R ≃ₐ[R] S R,
      E t₀ = C a * u₀ + C b * v₀ - t₀ - C r * t₀ ^ 2 := by
  let f := sub3 (C l * u₀ + C m * v₀ - C j * t₀ ^ 2)
    (C d * u₀ + C o * v₀) (t₀ : S R)
  let w : S R := u₀ + C j * t₀ ^ 2
  let g := sub3 (C δ * (C o * w - C m * v₀))
    (C δ * (C l * v₀ - C d * w)) (t₀ : S R)
  have hd : C δ * (C l * C o - C m * C d) = (1 : S R) := by
    simpa only [map_mul, map_sub, map_one] using congrArg (fun c : R => (C c : S R)) hi
  have hfg : f.comp g = AlgHom.id R (S R) := by
    apply comp3
    · simp only [f, g, w, map_mul, map_sub, map_add, map_pow, sc, su, sv, st]
      linear_combination u₀ * hd
    · simp only [f, g, w, map_mul, map_sub, map_add, map_pow, sc, su, sv, st]
      linear_combination v₀ * hd
    · simp only [f, g, st]
  have hgf : g.comp f = AlgHom.id R (S R) := by
    apply comp3
    · simp only [f, g, w, map_mul, map_sub, map_add, map_pow, sc, su, sv, st]
      linear_combination (u₀ + C j * t₀ ^ 2) * hd
    · simp only [f, g, w, map_mul, map_sub, map_add, map_pow, sc, su, sv, st]
      linear_combination v₀ * hd
    · simp only [f, g, st]
  obtain ⟨N, hN⟩ := square_chart p s k
  let M := AlgEquiv.ofAlgHom f g hfg hgf
  refine ⟨N.trans M, ?_⟩
  change M (N t₀) = _
  rw [hN]
  change f _ = _
  simp only [ha, hb, hr, f, map_mul, map_sub, map_add, map_pow, sc, su, sv, st]
  ring

private theorem inv_witness (q : R) (hq : IsUnit q) : ∃ i : R, i * q = 1 := by
  obtain ⟨e, rfl⟩ := hq
  exact ⟨↑(e⁻¹), by simp⟩

-- The four principal opens below cover the complement of the base origin:
-- when x=h=0, the other two defining functions restrict to -y² and z³.
theorem sixfold_rectification_off_vertex (x y z h : R)
    (hopen : IsUnit x ∨ IsUnit h ∨ IsUnit (x * z - y ^ 2) ∨
      IsUnit (x * h ^ 2 - 2 * y * z * h + z ^ 3)) :
    ∃ E : MvPolynomial (Fin 3) R ≃ₐ[R] MvPolynomial (Fin 3) R,
      E (X 2) = C (x * z - y ^ 2) * X 0 +
        C (x * h ^ 2 - 2 * y * z * h + z ^ 3) * X 1 -
        X 2 - C (x * h - y * z) * X 2 ^ 2 := by
  let a := x * z - y ^ 2
  let b := x * h ^ 2 - 2 * y * z * h + z ^ 3
  let r := x * h - y * z
  let c := y * h - z ^ 2
  change IsUnit x ∨ IsUnit h ∨ IsUnit a ∨ IsUnit b at hopen
  change ∃ E : S R ≃ₐ[R] S R, E t₀ = C a * u₀ + C b * v₀ - t₀ - C r * t₀ ^ 2
  have Hx : x * b = z ^ 2 * a + r ^ 2 := by dsimp [a, b, r]; ring
  have Hh : h ^ 2 * a = z * b - c ^ 2 := by dsimp [a, b, c]; ring
  have Hr : h * r = b + z * c := by dsimp [r, b, c]; ring
  rcases hopen with hx | hh | ha | hb
  · obtain ⟨i, hi⟩ := inv_witness _ hx
    apply prepared a b r a r 0 1 1 (z ^ 2 * i) 0 i x
    · simpa [mul_comm] using hi
    · ring
    · calc
        b = (i * x) * b := by rw [hi, one_mul]
        _ = a * (z ^ 2 * i) + r ^ 2 * i := by rw [mul_assoc, Hx]; ring
    · ring
  · obtain ⟨i, hi⟩ := inv_witness _ hh
    have hi₂ : i ^ 2 * h ^ 2 = 1 := by rw [← mul_pow, hi, one_pow]
    apply prepared a b r b c i (z * i) (z * i ^ 2) 1 (-(i ^ 2)) 0 (h ^ 2)
    · simpa [mul_comm] using hi₂
    · calc
        a = (i ^ 2 * h ^ 2) * a := by rw [hi₂, one_mul]
        _ = b * (z * i ^ 2) + c ^ 2 * (-(i ^ 2)) := by rw [mul_assoc, Hh]; ring
    · ring
    · calc
        r = (i * h) * r := by rw [hi, one_mul]
        _ = b * i + c * (z * i) := by rw [mul_assoc, Hr]; ring
  · obtain ⟨i, hi⟩ := inv_witness _ ha
    apply prepared a b r 1 0 r 0 a b 0 1 i
    · simpa using hi
    · ring
    · ring
    · ring
  · obtain ⟨i, hi⟩ := inv_witness _ hb
    apply prepared a b r 1 0 r 0 a b (-1) 0 i
    · simpa using hi
    · ring
    · ring
    · ring

end SixfoldOffVertex
```
