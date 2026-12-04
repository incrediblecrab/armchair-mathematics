```lean
set_option maxHeartbeats 2400000 in
theorem computes_sum_of_paired_interpolant {F V I : Type} [Field F] [Fintype I] [DecidableEq I]
    (p : (I → Bool) → MvPolynomial V F) {s : ℕ}
    (h : Computes
      (∑ e : I → Bool,
        rename (fun v : V => (Sum.inl (Sum.inl v) : (V ⊕ I) ⊕ I)) (p e) *
          ∏ i : I,
            (if e i then X (Sum.inl (Sum.inr i)) else 1 - X (Sum.inl (Sum.inr i))) *
            (if e i then X (Sum.inr i) else 1 - X (Sum.inr i))) s) :
    Computes (∑ e : I → Bool, p e) (9 * s) := by
  classical
  let A := MvPolynomial V F
  let W := (V ⊕ I) ⊕ I
  let Q := QuadraticAlgebra A (-1 : A) (1 : A)
  let t : Q := ⟨0, 1⟩
  let ι : A →+* Q := algebraMap A Q
  let σ : W → Q := Sum.elim (Sum.elim (fun v : V => ι (X v)) (fun _ : I => t))
    (fun _ : I => 1 - t)
  let H : MvPolynomial W F →+* Q := MvPolynomial.eval₂Hom (ι.comp C) σ
  have HX (w : W) : H (X w) = σ w := by simp [H]
  have HC (c : F) : H (C c) = ι (C c) := by simp [H]
  have hroot : t * (1 - t) = 1 := by
    have ht₀ : t.re = (0 : A) := rfl
    have ht₁ : t.im = (1 : A) := rfl
    have hu₀ : (1 - t : Q).re = (1 : A) - 0 := rfl
    have hu₁ : (1 - t : Q).im = (0 : A) - 1 := rfl
    have h₀ : (1 : Q).re = (1 : A) := rfl
    have h₁ : (1 : Q).im = (0 : A) := rfl
    ext1 <;> change _ + _ = _ <;>
      simp only [hu₀, hu₁, ht₀, ht₁, h₀, h₁] <;> ring
  let inc : V → W := fun v => .inl (.inl v)
  have ren (f : MvPolynomial V F) : H (rename inc f) = ι f := by
    induction f using MvPolynomial.induction_on with
    | C c => simpa only [MvPolynomial.rename_C] using HC c
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f v hf => simp only [map_mul, MvPolynomial.rename_X, HX, hf] <;> rfl
  let fac (e : I → Bool) (i : I) : MvPolynomial W F :=
    (if e i then X (.inl (.inr i)) else 1 - X (.inl (.inr i))) *
    (if e i then X (.inr i) else 1 - X (.inr i))
  have hfac (e : I → Bool) (i : I) : H (fac e i) = 1 := by
    cases he : e i
    · simpa [fac, he, HX, σ, mul_comm] using hroot
    · simpa [fac, he, HX, σ] using hroot
  let B : MvPolynomial W F := ∑ e : I → Bool, rename inc (p e) * ∏ i : I, fac e i
  change Computes B s at h
  have hB : H B = ι (∑ e : I → Bool, p e) := by
    simp only [B, map_sum, map_mul, map_prod, ren, hfac, Finset.prod_const_one, mul_one]
  let Leaf (u : A) : Prop := (∃ v : V, u = X v) ∨ ∃ c : F, u = C c
  have xleaf (w : W) : Leaf (H (X w)).re ∧ Leaf (H (X w)).im := by
    rw [HX]
    rcases w with (v | i) | i
    · exact ⟨Or.inl ⟨v, rfl⟩, Or.inr ⟨0, by change (0 : A) = C (0 : F); simp⟩⟩
    · exact ⟨Or.inr ⟨0, by change (0 : A) = C (0 : F); simp⟩,
        Or.inr ⟨1, by change (1 : A) = C (1 : F); simp⟩⟩
    · exact ⟨Or.inr ⟨1, by change (1 : A) - 0 = C (1 : F); simp⟩,
        Or.inr ⟨-1, by change (0 : A) - 1 = C (-1 : F); simp⟩⟩
  have cleaf (c : F) : Leaf (H (C c)).re ∧ Leaf (H (C c)).im := by
    rw [HC]
    exact ⟨Or.inr ⟨c, rfl⟩, Or.inr ⟨0, by change (0 : A) = C (0 : F); simp⟩⟩
  have realMul (x y : Q) : (x * y).re =
      x.re * y.re + C (-1 : F) * (x.im * y.im) := by
    change _ + _ = _
    simp <;> ring
  have imagMul (x y : Q) : (x * y).im =
      (x.re * y.im + x.im * y.re) + x.im * y.im := by
    change _ + _ = _
    simp <;> ring
  obtain ⟨l, hl, o, ho, hout⟩ := h
  let R (k : ℕ) : A := (H (l k)).re
  let J (k : ℕ) : A := (H (l k)).im
  let M (k : ℕ) : Prop := ∃ u : ℕ × ℕ, u.1 < k ∧ u.2 < k ∧ l k = l u.1 * l u.2
  let ab (k : ℕ) : ℕ × ℕ := if hm : M k then Classical.choose hm else (0, 0)
  let a (k : ℕ) := (ab k).1
  let b (k : ℕ) := (ab k).2
  let v (k j : ℕ) : A :=
    match j with
    | 7 => R k
    | 8 => J k
    | _ => if M k then
        match j with
        | 0 => C (-1 : F)
        | 1 => R (a k) * R (b k)
        | 2 => J (a k) * J (b k)
        | 3 => C (-1 : F) * (J (a k) * J (b k))
        | 4 => R (a k) * J (b k)
        | 5 => J (a k) * R (b k)
        | _ => R (a k) * J (b k) + J (a k) * R (b k)
      else C (0 : F)
  let L (n : ℕ) := v (n / 9) (n % 9)
  have block (k j : ℕ) (hj : j < 9) : L (9*k+j) = v k j := by
    have h₁ : (9*k+j)/9 = k := by omega
    have h₂ : (9*k+j)%9 = j := by omega
    simp only [L, h₁, h₂]
  have hR (k : ℕ) : L (9*k+7) = R k := block k 7 (by decide)
  have hJ (k : ℕ) : L (9*k+8) = J k := block k 8 (by decide)
  let G (n : ℕ) : Prop :=
    (∃ w : V, L n = X w) ∨ (∃ c : F, L n = C c) ∨
    (∃ i < n, ∃ j < n, L n = L i + L j) ∨ (∃ i < n, ∃ j < n, L n = L i * L j)
  have leaf {n : ℕ} (hh : Leaf (L n)) : G n := by
    rcases hh with hh | hh
    · exact Or.inl hh
    · exact Or.inr (Or.inl hh)
  have plus {n i j : ℕ} (hi : i < n) (hj : j < n) (hh : L n = L i + L j) : G n :=
    Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, hh⟩))
  have times {n i j : ℕ} (hi : i < n) (hj : j < n) (hh : L n = L i * L j) : G n :=
    Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, hh⟩))
  refine ⟨L, ?_, 9*o+7, by omega, ?_⟩
  · intro n hn
    change G n
    obtain ⟨k, j, hk, hj, rfl⟩ :
        ∃ k j : ℕ, k < s ∧ j < 9 ∧ n = 9*k+j :=
      ⟨n/9, n%9, by omega, by omega, by omega⟩
    by_cases hm : M k
    · have hs : a k < k ∧ b k < k ∧ l k = l (a k) * l (b k) := by
        simpa [a, b, ab, hm] using Classical.choose_spec hm
      obtain ⟨ha, hb, he⟩ := hs
      have hr : R k = R (a k) * R (b k) + C (-1 : F) * (J (a k) * J (b k)) := by
        simpa only [R, J, he, map_mul] using realMul (H (l (a k))) (H (l (b k)))
      have hi : J k = (R (a k) * J (b k) + J (a k) * R (b k)) + J (a k) * J (b k) := by
        simpa only [R, J, he, map_mul] using imagMul (H (l (a k))) (H (l (b k)))
      interval_cases j
      · exact leaf (Or.inr ⟨-1, by simp (disch := decide) only [block, v, if_pos hm]⟩)
      · exact times (i := 9*a k+7) (j := 9*b k+7) (by omega) (by omega)
          (by simp (disch := decide) only [block, v, if_pos hm])
      · exact times (i := 9*a k+8) (j := 9*b k+8) (by omega) (by omega)
          (by simp (disch := decide) only [block, v, if_pos hm])
      · exact times (i := 9*k+0) (j := 9*k+2) (by omega) (by omega)
          (by simp (disch := decide) only [block, v, if_pos hm])
      · exact times (i := 9*a k+7) (j := 9*b k+8) (by omega) (by omega)
          (by simp (disch := decide) only [block, v, if_pos hm])
      · exact times (i := 9*a k+8) (j := 9*b k+7) (by omega) (by omega)
          (by simp (disch := decide) only [block, v, if_pos hm])
      · exact plus (i := 9*k+4) (j := 9*k+5) (by omega) (by omega)
          (by simp (disch := decide) only [block, v, if_pos hm])
      · exact plus (i := 9*k+1) (j := 9*k+3) (by omega) (by omega)
          (by simp (disch := decide) only [block, v, if_pos hm, hr])
      · exact plus (i := 9*k+6) (j := 9*k+2) (by omega) (by omega)
          (by simp (disch := decide) only [block, v, if_pos hm, hi])
    · by_cases hj' : j < 7
      · apply leaf
        apply Or.inr
        refine ⟨0, ?_⟩
        interval_cases j <;> simp (disch := decide) only [block, v, if_neg hm]
      · have hp : G (9*k+7) ∧ G (9*k+8) := by
          rcases hl k hk with ⟨w, he⟩ | ⟨c, he⟩ | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
          · obtain ⟨hx, hy⟩ := xleaf w
            exact ⟨leaf (by simpa only [hR, R, he] using hx),
              leaf (by simpa only [hJ, J, he] using hy)⟩
          · obtain ⟨hx, hy⟩ := cleaf c
            exact ⟨leaf (by simpa only [hR, R, he] using hx),
              leaf (by simpa only [hJ, J, he] using hy)⟩
          · exact ⟨plus (i := 9*i+7) (j := 9*j+7) (by omega) (by omega)
                (by simp only [hR, R, he, map_add] <;> rfl),
              plus (i := 9*i+8) (j := 9*j+8) (by omega) (by omega)
                (by simp only [hJ, J, he, map_add] <;> rfl)⟩
          · exact (hm ⟨(i,j), hi, hj, he⟩).elim
        rcases (show j = 7 ∨ j = 8 by omega) with rfl | rfl
        · exact hp.1
        · exact hp.2
  · rw [hR]
    change (H (l o)).re = _
    rw [hout, hB]
    first
    | rfl
    | change Finset.sum _ p = Finset.sum _ p
      apply congrArg (fun u : Finset (I → Bool) => u.sum p)
      ext e <;> simp only [Finset.mem_univ]
```
