```lean
private theorem marked_cauchy_mask {ι J : Type*} [Fintype ι]
    (x a : ι → ℝ) (r y : J → ℝ) (hr : Function.Injective r)
    (hxr : ∀ i j, x i ≠ r j) (h : ∀ j, (∑ i, a i / (x i - r j)) = 0)
    (S : Finset J) (b : ℝ) (hb : ∀ j ∈ S, b ≠ r j) (hxb : ∀ i, x i ≠ b)
    (hbase : (∑ i, a i / (x i - b)) = 0) :
    (∑ i, a i / (x i - b) * ∏ j ∈ S, ((x i - y j) / (x i - r j))) = 0 := by
  classical
  induction S using Finset.induction_on generalizing b with
  | empty => simpa using hbase
  | @insert j S hj ih =>
    have hbj : b ≠ r j := hb j (Finset.mem_insert_self _ _)
    have h₁ := ih b (fun k hk => hb k (Finset.mem_insert_of_mem hk)) hxb hbase
    have h₂ := ih (r j) (fun k hk he => hj ((hr he).symm ▸ hk))
      (fun i => hxr i j) (h j)
    let B := (b - y j) / (b - r j)
    let C := (y j - r j) / (b - r j)
    let W (i : ι) := ∏ k ∈ S, ((x i - y k) / (x i - r k))
    calc
      _ = ∑ i, (B * (a i / (x i - b)) + C * (a i / (x i - r j))) * W i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.prod_insert hj, ← mul_assoc]
        apply congrArg (fun z : ℝ => z * W i)
        dsimp [B, C]
        field_simp [sub_ne_zero.mpr hbj, sub_ne_zero.mpr (hxb i),
          sub_ne_zero.mpr (hxr i j)] <;> ring
      _ = B * (∑ i, a i / (x i - b) * W i) +
          C * (∑ i, a i / (x i - r j) * W i) := by
        simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
      _ = 0 := by
        change (∑ i, a i / (x i - b) * W i) = 0 at h₁
        change (∑ i, a i / (x i - r j) * W i) = 0 at h₂
        rw [h₁, h₂]; ring

private theorem marked_gram_exchange {ι n : Type*} [Fintype ι] [Fintype n]
    (a : ι → ℝ) (f : ι → n → ℝ) (b : n → ℝ) :
    (∑ k, b k * ∑ i, a i * f i k) = ∑ i, a i * ∑ k, b k * f i k := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem marked_gram_relation {ι n m : Type*} [Fintype ι] [Fintype n] [Fintype m]
    (w : ι → n → ℝ) (v : ι → m → ℝ)
    (hg : ∀ i j, (∑ k, w i k * w j k) = ∑ p, v i p * v j p)
    (a : ι → ℝ) (ha : ∀ k, (∑ i, a i * w i k) = 0) :
    ∀ p, (∑ i, a i * v i p) = 0 := by
  classical
  let b (p : m) := ∑ i, a i * v i p
  have hrow (i : ι) : (∑ p, b p * v i p) = 0 := calc
    _ = ∑ p, v i p * ∑ j, a j * v j p := by
      apply Finset.sum_congr rfl
      intro p _
      exact mul_comm _ _
    _ = ∑ j, a j * ∑ p, v i p * v j p := marked_gram_exchange a v (v i)
    _ = ∑ j, a j * ∑ k, w i k * w j k := by simp only [hg]
    _ = ∑ k, w i k * ∑ j, a j * w j k := (marked_gram_exchange a w (w i)).symm
    _ = 0 := by simp [ha]
  have hs : (∑ p, (b p) ^ 2) = 0 := calc
    _ = ∑ p, b p * ∑ i, a i * v i p := by simp only [b, pow_two]
    _ = ∑ i, a i * ∑ p, b p * v i p := marked_gram_exchange a v b
    _ = 0 := by simp [hrow]
  intro p
  have hle : (b p) ^ 2 ≤ ∑ j, (b j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (b j)) (Finset.mem_univ p)
  rw [hs] at hle
  change b p = 0
  simpa using le_antisymm hle (sq_nonneg _)

/-- A size obstruction for the two-point Gram identity of a marked resolvent.
With `d = card J + 1` distinct active poles and `k = card I` independent
sampled mark vectors, `d - 1` further nonzero samples force size at least
`k + d - 1`. There is no splitting hypothesis on the complementary branches. -/
theorem marked_cauchy_sample_size {I J M N : Type*}
    [Fintype I] [Fintype J] [Fintype M] [Fintype N]
    (x : I ⊕ J → ℝ) (r c : Option J → ℝ)
    (hx : Function.Injective x) (hr : Function.Injective r)
    (hxr : ∀ i l, x i ≠ r l) (hc : ∀ l, c l ≠ 0)
    (v : I ⊕ J → M → ℝ) (w : I ⊕ J → N → ℝ)
    (hI : LinearIndependent ℝ (fun i : I => v (Sum.inl i)))
    (hJ : ∀ j : J, ∃ m, v (Sum.inr j) m ≠ 0)
    (hg : ∀ i j, (∑ k, w i k * w j k) =
      ∑ p : Option J × M,
        (c p.1 * (v i p.2 / (x i - r p.1))) * (c p.1 * (v j p.2 / (x j - r p.1)))) :
    Fintype.card I + Fintype.card J ≤ Fintype.card N := by
  classical
  let Y (i : I ⊕ J) (p : Option J × M) := c p.1 * (v i p.2 / (x i - r p.1))
  have hw : LinearIndependent ℝ w := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha
    have ha₀ (k : N) : (∑ i, a i * w i k) = 0 := by
      simpa [Finset.sum_apply] using congrFun ha k
    have hY := marked_gram_relation w Y hg a ha₀
    have hrow (l : Option J) (m : M) : (∑ i, (a i * v i m) / (x i - r l)) = 0 := by
      apply mul_left_cancel₀ (hc l)
      rw [mul_zero, Finset.mul_sum]
      calc
        _ = ∑ i, a i * Y i (l, m) := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp [Y]
          ring
        _ = 0 := hY (l, m)
    let W (S : Finset J) (i : I ⊕ J) := (1 / (x i - r none)) *
      ∏ j ∈ S, ((x i - x (Sum.inr j)) / (x i - r (some j)))
    have htest (S : Finset J) (m : M) : (∑ i, (a i * W S i) * v i m) = 0 := calc
      _ = ∑ i, (a i * v i m) / (x i - r none) *
          ∏ j ∈ S, ((x i - x (Sum.inr j)) / (x i - r (some j))) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [W, div_eq_mul_inv, one_mul]
        ring
      _ = 0 := marked_cauchy_mask x (fun i => a i * v i m) (fun j => r (some j))
        (fun j => x (Sum.inr j)) (fun _ _ he => Option.some.inj (hr he))
        (fun i j => hxr i (some j)) (fun j => hrow (some j) m) S (r none)
        (fun _ _ he => by cases hr he) (fun i => hxr i none) (hrow none m)
    have hzero (S : Finset J) (j : J) (hj : j ∈ S) : W S (Sum.inr j) = 0 := by
      apply mul_eq_zero_of_right
      exact Finset.prod_eq_zero hj (by simp)
    have hne (S : Finset J) (i : I ⊕ J) (hi : ∀ j ∈ S, i ≠ Sum.inr j) : W S i ≠ 0 := by
      apply mul_ne_zero (div_ne_zero one_ne_zero (sub_ne_zero.mpr (hxr i none)))
      exact Finset.prod_ne_zero_iff.mpr fun j hj =>
        div_ne_zero (sub_ne_zero.mpr (fun he => hi j hj (hx he)))
          (sub_ne_zero.mpr (hxr i (some j)))
    have hbase : (∑ i : I, (a (Sum.inl i) * W Finset.univ (Sum.inl i)) •
        v (Sum.inl i)) = 0 := by
      funext m
      have hh := htest Finset.univ m
      rw [Fintype.sum_sum_type] at hh
      simpa [Finset.sum_apply, hzero] using hh
    have hleft (i : I) : a (Sum.inl i) = 0 := by
      have he := Fintype.linearIndependent_iff.mp hI _ hbase
      have hz : a (Sum.inl i) * W Finset.univ (Sum.inl i) = 0 := by
        first | exact he i | exact congrFun he i
      exact (mul_eq_zero.mp hz).resolve_right (hne _ _ (by simp))
    have hall (i : I ⊕ J) : a i = 0 := by
      cases i with
      | inl i => exact hleft i
      | inr j =>
        let S := (Finset.univ : Finset J).erase j
        obtain ⟨m, hm⟩ := hJ j
        have hh := htest S m
        rw [Fintype.sum_sum_type] at hh
        have hsum : (∑ k : J, (a (Sum.inr k) * W S (Sum.inr k)) * v (Sum.inr k) m) = 0 := by
          simpa only [hleft, zero_mul, Finset.sum_const_zero, zero_add] using hh
        rw [Finset.sum_eq_single j] at hsum
        · have hnj : W S (Sum.inr j) ≠ 0 := by
            apply hne
            intro k hk he
            have he' : j = k := Sum.inr.inj he
            subst k
            simpa [S] using hk
          exact (mul_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right hm)).resolve_right hnj
        · intro k _ hkj
          rw [hzero S k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ _⟩), mul_zero, zero_mul]
        · simp
    first | exact hall | exact funext hall
  simpa using hw.fintype_card_le_finrank
```
