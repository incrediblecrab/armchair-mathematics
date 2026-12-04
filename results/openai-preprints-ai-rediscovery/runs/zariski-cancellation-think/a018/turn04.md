```lean
theorem affine_modification_graph_center_lifts
    {B : Type} [CommRing B] (a u : B) (f : Polynomial B)
    (hcenter : Ideal.span ({Polynomial.C a, f} : Set (Polynomial B)) =
      Ideal.span ({Polynomial.C a, Polynomial.X - Polynomial.C u} : Set (Polynomial B)))
    (d : ℕ) :
    ∃ v : B, Ideal.span ({Polynomial.C (a ^ d), f} : Set (Polynomial B)) =
      Ideal.span ({Polynomial.C (a ^ d), Polynomial.X - Polynomial.C v} :
        Set (Polynomial B)) := by
  have mem₂ (b : B) (t p : Polynomial B) :
      p ∈ Ideal.span ({Polynomial.C b, t} : Set (Polynomial B)) ↔
        ∃ k l : Polynomial B, p = Polynomial.C b * k + t * l := by
    have hset : ({Polynomial.C b, t} : Set (Polynomial B)) =
        {Polynomial.C b} ∪ {t} := by
      ext r
      simp
      tauto
    rw [hset, Ideal.span_union]
    constructor
    · intro hp
      obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.mp hp
      obtain ⟨k, hk⟩ : Polynomial.C b ∣ r := Ideal.mem_span_singleton.mp hr
      obtain ⟨l, hl⟩ : t ∣ s := Ideal.mem_span_singleton.mp hs
      exact ⟨k, l, by rw [← hk, ← hl]; exact hrs.symm⟩
    · rintro ⟨k, l, rfl⟩
      exact Submodule.mem_sup.mpr
        ⟨Polynomial.C b * k, Ideal.mem_span_singleton.mpr ⟨k, rfl⟩,
          t * l, Ideal.mem_span_singleton.mpr ⟨l, rfl⟩, rfl⟩

  have diff (p : Polynomial B) (v : B) :
      Polynomial.X - Polynomial.C v ∣ p - Polynomial.C (p.eval v) := by
    have step (q : Polynomial B)
        (hq : Polynomial.X - Polynomial.C v ∣ q - Polynomial.C (q.eval v)) :
        Polynomial.X - Polynomial.C v ∣
          q * Polynomial.X - Polynomial.C ((q * Polynomial.X).eval v) := by
      obtain ⟨s, hs⟩ := hq
      refine ⟨s * Polynomial.X + Polynomial.C (q.eval v), ?_⟩
      rw [Polynomial.eval_mul, Polynomial.eval_X, map_mul]
      linear_combination Polynomial.X * hs
    induction p using Polynomial.induction_on with
    | C c => simp
    | add p q hp hq =>
      obtain ⟨k, hk⟩ := hp
      obtain ⟨l, hl⟩ := hq
      refine ⟨k + l, ?_⟩
      rw [Polynomial.eval_add, map_add]
      linear_combination hk + hl
    | monomial n c ih =>
      simpa only [pow_succ, ← mul_assoc] using step _ ih

  let Good (m : B) : Prop := ∃ (v c : B) (k l : Polynomial B),
    f.eval v = m * c ∧ Polynomial.X - Polynomial.C v = Polynomial.C m * k + f * l
  have base : Good a := by
    obtain ⟨g, h, hf⟩ := (mem₂ a (Polynomial.X - Polynomial.C u) f).mp (by
      rw [← hcenter]
      exact Ideal.subset_span (by simp))
    obtain ⟨k, l, hz⟩ := (mem₂ a f (Polynomial.X - Polynomial.C u)).mp (by
      rw [hcenter]
      exact Ideal.subset_span (by simp))
    refine ⟨u, g.eval u, k, l, ?_, hz⟩
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
      using congrArg (Polynomial.eval u) hf
  have weaken {r s : B} (hrs : r ∣ s) (h : Good s) : Good r := by
    obtain ⟨b, rfl⟩ := hrs
    obtain ⟨v, c, k, l, hv, hz⟩ := h
    exact ⟨v, b * c, Polynomial.C b * k, l, by simpa only [mul_assoc] using hv,
      by simpa only [map_mul, mul_assoc] using hz⟩

  have square (m : B) (hm : Good m) : Good (m * m) := by
    obtain ⟨v, c, k, l, hv, hz⟩ := hm
    let w := v + m * k.eval v
    obtain ⟨s, hs⟩ := diff k v
    let K := s * k
    let L := l + Polynomial.C m * s * l
    have hw : Polynomial.X - Polynomial.C w = Polynomial.C (m * m) * K + f * L := by
      have he : Polynomial.X - Polynomial.C w =
          Polynomial.C m * (k - Polynomial.C (k.eval v)) + f * l := by
        dsimp only [w]
        rw [map_add, map_mul]
        linear_combination hz
      rw [he, hs, hz, map_mul]
      dsimp only [K, L]
      ring

    obtain ⟨t, ht⟩ := diff f v
    let b := c + k.eval v * t.eval w
    have hb : f.eval w = m * b := by
      have he := congrArg (Polynomial.eval w) ht
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] at he
      have hwv : w - v = m * k.eval v := by dsimp only [w]; ring
      rw [hwv, hv] at he
      dsimp only [b]
      linear_combination he

    have h₀ := congrArg (Polynomial.eval w) hw
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_X, sub_self] at h₀
    have h₁ := congrArg (fun p : Polynomial B => p.derivative.eval w) hw
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      Polynomial.derivative_add, Polynomial.derivative_mul, sub_zero, zero_mul, mul_zero,
      zero_add, add_zero, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add] at h₁
    refine ⟨w, f.eval w * K.derivative.eval w - f.derivative.eval w * K.eval w +
      b ^ 2 * L.derivative.eval w, K, L, ?_, hw⟩
    calc
      f.eval w = (m * m) *
          (f.eval w * K.derivative.eval w - f.derivative.eval w * K.eval w) +
          (f.eval w) ^ 2 * L.derivative.eval w := by
        linear_combination f.eval w * h₁ - f.derivative.eval w * h₀
      _ = _ := by rw [hb]; ring

  have higher (n : ℕ) : Good (a ^ (n + 1)) := by
    induction n with
    | zero => simpa using base
    | succ n ih =>
      refine weaken (s := a ^ (n + 1) * a ^ (n + 1)) ⟨a ^ n, ?_⟩ (square _ ih)
      simp only [pow_succ]
      ring
  have hd : Good (a ^ d) := by
    cases d with
    | zero => simpa using weaken (one_dvd a) base
    | succ n => exact higher n
  obtain ⟨v, c, k, l, hv, hz⟩ := hd
  obtain ⟨t, ht⟩ := diff f v
  have gen_le (p q : Polynomial B)
      (hp : p ∈ Ideal.span ({Polynomial.C (a ^ d), q} : Set (Polynomial B))) :
      Ideal.span ({Polynomial.C (a ^ d), p} : Set (Polynomial B)) ≤
        Ideal.span ({Polynomial.C (a ^ d), q} : Set (Polynomial B)) := by
    apply Ideal.span_le.mpr
    intro z hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h
    · rw [h]
      exact Ideal.subset_span (by simp)
    · rw [h]
      exact hp
  refine ⟨v, le_antisymm (gen_le _ _ ((mem₂ _ _ _).mpr ⟨Polynomial.C c, t, ?_⟩))
    (gen_le _ _ ((mem₂ _ _ _).mpr ⟨k, l, hz⟩))⟩
  rw [hv, map_mul] at ht
  linear_combination ht
```
