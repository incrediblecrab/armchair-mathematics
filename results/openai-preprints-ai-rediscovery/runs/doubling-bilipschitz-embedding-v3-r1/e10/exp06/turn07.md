```lean
namespace ProductFold

def toggle {q : ℕ} (A B : Finset (Fin q)) : Finset (Fin q) :=
  Finset.univ.filter (fun i => if i ∈ A then i ∉ B else i ∈ B)

theorem toggle_twice {q : ℕ} (A B : Finset (Fin q)) :
    toggle A (toggle A B) = B := by
  ext i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [toggle, ha, hb]

theorem mixed_cover_count {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    (q h n : ℕ) (p : Finset (Fin q) → S) (o : S) (r : ℝ) (hr : 0 < r)
    (hball : ∀ A, dist (p A) o < (2 : ℝ)^n * r)
    (hsep : ∀ A B, h < (toggle A B).card → 2*r ≤ dist (p A) (p B)) :
    2^q ≤ b^n * ∑ j ∈ Finset.range (h+1), q.choose j := by
  classical
  obtain ⟨C, hC, hcov⟩ := partition_doubling_cover S b hb o r hr n
  let cell (c : S) := Finset.univ.filter (fun A : Finset (Fin q) => dist (p A) c < r)
  let layer (j : ℕ) := (Finset.univ : Finset (Fin q)).powersetCard j
  have bound (c : S) : (cell c).card ≤ ∑ j ∈ Finset.range (h+1), q.choose j := by
    by_cases hem : (cell c).Nonempty
    · obtain ⟨A, hA⟩ := hem
      have inj : Function.Injective (toggle A) := fun X Y e => by
        simpa only [toggle_twice] using congrArg (toggle A) e
      have sub : (cell c).image (toggle A) ⊆ (Finset.range (h+1)).biUnion layer := by
        intro Z hZ
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hZ
        have hdist : dist (p A) (p B) < 2*r := by
          have ha : dist (p A) c < r := (Finset.mem_filter.mp hA).2
          have hb' : dist (p B) c < r := (Finset.mem_filter.mp hB).2
          have ht := dist_triangle (p A) c (p B)
          rw [dist_comm c (p B)] at ht
          linarith
        have hm : (toggle A B).card ≤ h := by
          by_contra! hn
          exact (not_le_of_gt hdist) (hsep A B hn)
        exact Finset.mem_biUnion.mpr ⟨(toggle A B).card, Finset.mem_range.mpr (by omega),
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
      calc
        (cell c).card = ((cell c).image (toggle A)).card :=
          (Finset.card_image_of_injective _ inj).symm
        _ ≤ ((Finset.range (h+1)).biUnion layer).card := Finset.card_le_card sub
        _ ≤ ∑ j ∈ Finset.range (h+1), (layer j).card := Finset.card_biUnion_le
        _ = _ := by simp [layer, Finset.card_powersetCard]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hem]
  have sub : (Finset.univ : Finset (Finset (Fin q))) ⊆ C.biUnion cell := by
    intro A _
    obtain ⟨c, hc, hpc⟩ := hcov (p A) (hball A)
    exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩⟩
  calc
    2^q = (Finset.univ : Finset (Finset (Fin q))).card := by simp
    _ ≤ (C.biUnion cell).card := Finset.card_le_card sub
    _ ≤ ∑ c ∈ C, (cell c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ C, ∑ j ∈ Finset.range (h+1), q.choose j :=
      Finset.sum_le_sum (fun c _ => bound c)
    _ = C.card * ∑ j ∈ Finset.range (h+1), q.choose j := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hC

theorem binomial_quarter_weight (q h : ℕ) (hh : h ≤ q) :
    (∑ j ∈ Finset.range (h+1), q.choose j) * 3^(q-h) ≤ 4^q := by
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ j ∈ Finset.range (h+1), 3^(q-j) * q.choose j := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ ∑ j ∈ Finset.range (q+1), 3^(q-j) * q.choose j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      intros
      exact Nat.zero_le _
    _ = 4^q := by simpa using (add_pow (1 : ℕ) 3 q).symm

theorem quarter_entropy_cap (q L : ℕ)
    (H : 2^q ≤ 2^L * ∑ j ∈ Finset.range (q/4+1), q.choose j) : q ≤ 6*L := by
  let V := ∑ j ∈ Finset.range (q/4+1), q.choose j
  have hw : V * 3^(q-q/4) ≤ 4^q := binomial_quarter_weight q (q/4) (by omega)
  have hc : 2^q * 3^(q-q/4) ≤ 2^L * 4^q := calc
    _ ≤ (2^L * V) * 3^(q-q/4) := Nat.mul_le_mul_right _ H
    _ = 2^L * (V * 3^(q-q/4)) := Nat.mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_left _ hw
  have swap (a i j : ℕ) : (a^i)^j = (a^j)^i := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm i j]
  by_contra! hg
  have hl : ((2 : ℕ)^L)^24 < 16^q := calc
    _ = 2^(L*24) := (pow_mul ..).symm
    _ < 2^(4*q) := Nat.pow_lt_pow_right (by decide) (by omega)
    _ = _ := by rw [pow_mul]; rfl
  have ht : ((3 : ℕ)^18)^q ≤ (3^(q-q/4))^24 := by
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have bad : (2^L * 4^q)^24 < (2^q * 3^(q-q/4))^24 := calc
    _ = ((2:ℕ)^L)^24 * (4^24)^q := by rw [mul_pow, swap 4 q 24]
    _ < 16^q * (4^24)^q := Nat.mul_lt_mul_of_pos_right hl (by positivity)
    _ = (16*4^24)^q := (mul_pow ..).symm
    _ ≤ (2^24*3^18)^q := Nat.pow_le_pow_left (by decide) _
    _ = (2^q)^24 * (3^18)^q := by rw [mul_pow, swap 2 24 q]
    _ ≤ (2^q)^24 * (3^(q-q/4))^24 := Nat.mul_le_mul_left _ ht
    _ = _ := (mul_pow ..).symm
  exact bad.not_ge (Nat.pow_le_pow_left hc _)

theorem mixed_scale_cap {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    (q n B : ℕ) (hB : b ≤ 2^B) (p : Finset (Fin q) → S) (o : S)
    (s D : ℝ) (hs : 0 < s) (hD : 0 < D) (hn : 16*D < (2:ℝ)^n)
    (upper : ∀ A, dist (p A) o ^ 2 ≤ (q:ℝ)*s^2)
    (lower : ∀ A C, q/4 < (toggle A C).card →
      ((toggle A C).card:ℝ)*(s/(4*D))^2 ≤ dist (p A) (p C)^2) :
    q ≤ 6*(B*n) := by
  by_cases hq : q = 0
  · simp [hq]
  have hqr : (0:ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero hq)
  have hroot := Real.sqrt_pos.2 hqr
  let r := Real.sqrt q * s / (16*D)
  have hr : 0 < r := by dsimp [r]; positivity
  have hball (A) : dist (p A) o < (2:ℝ)^n * r := by
    have H : dist (p A) o ^ 2 ≤ (Real.sqrt q * s)^2 := by
      rw [mul_pow, Real.sq_sqrt hqr.le]
      exact upper A
    have H' : dist (p A) o ≤ Real.sqrt q * s := by
      simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (mul_pos hroot hs).le]
        using Real.sqrt_le_sqrt H
    apply H'.trans_lt
    dsimp [r]
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_right hn (mul_pos hroot hs)]
  have hsep (A C) (h : q/4 < (toggle A C).card) : 2*r ≤ dist (p A) (p C) := by
    have hc : (q:ℝ) ≤ 4*((toggle A C).card:ℝ) := by
      exact_mod_cast (show q ≤ 4*(toggle A C).card by omega)
    have he : 2*r = (Real.sqrt q / 2)*(s/(4*D)) := by
      dsimp [r]
      field_simp [ne_of_gt hD] <;> ring
    have H : (2*r)^2 ≤ dist (p A) (p C)^2 := by
      apply le_trans _ (lower A C h)
      rw [he, mul_pow, div_pow, Real.sq_sqrt hqr.le]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ 2*r), Real.sqrt_sq dist_nonneg]
      using Real.sqrt_le_sqrt H
  apply quarter_entropy_cap
  calc
    _ ≤ b^n * _ := mixed_cover_count hb q (q/4) n p o r hr hball hsep
    _ ≤ (2^B)^n * _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB n)
    _ = _ := by rw [← pow_mul]

theorem scale_witness (v : ℕ → ℝ) (N : ℕ) (a T s : ℝ)
    (hstart : v 0 = a) (ha : a ≤ s) (hT : 2*T ≤ s)
    (hstep : ∀ i < N, v (i+1) ≤ v i + a) (hend : T ≤ v N) :
    ∃ i ≤ N, T ≤ v i ∧ v i ≤ s := by
  by_cases h : T ≤ a
  · exact ⟨0, Nat.zero_le _, hstart.symm ▸ h, hstart.symm ▸ ha⟩
  induction N with
  | zero => exact ⟨0, le_rfl, hend, hstart.trans_le ha⟩
  | succ N ih =>
    by_cases hp : T ≤ v N
    · obtain ⟨i, hi, hl, hu⟩ := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj)) hp
      exact ⟨i, hi.trans (Nat.le_succ _), hl, hu⟩
    · exact ⟨N+1, le_rfl, hend, by linarith [hstep N (Nat.lt_succ_self N)]⟩

theorem full_product_mixed_sq {S : Set RealL2}
    {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, PseudoMetricSpace (Y i)]
    (put : ((i : ι) → Y i) → S)
    (hsq : ∀ x y, dist (put x) (put y)^2 = ∑ i, dist (x i) (y i)^2)
    (u v : (i : ι) → Y i) {q : ℕ} (e : Fin q ↪ ι) :
    ∃ p : Finset (Fin q) → S, ∀ A C, dist (p A) (p C)^2 =
      ∑ k ∈ toggle A C, dist (u (e k)) (v (e k))^2 := by
  classical
  let g (A : Finset (Fin q)) (i : ι) : Y i := if i ∈ A.map e then v i else u i
  refine ⟨fun A => put (g A), ?_⟩
  intro A C
  let J := (Finset.univ : Finset (Fin q)).map e
  have hsum : (∑ i ∈ J, dist (g A i) (g C i)^2) = ∑ i, dist (g A i) (g C i)^2 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hn (T : Finset (Fin q)) : i ∉ T.map e := by
      intro h
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp h
      exact hi (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    simp [g, hn]
  rw [hsq (g A) (g C), ← hsum]
  simp only [J, Finset.sum_map, Function.comp_apply, toggle, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  have mem (T : Finset (Fin q)) : e k ∈ T.map e ↔ k ∈ T := by
    constructor
    · intro h
      obtain ⟨j, hj, hje⟩ := Finset.mem_map.mp h
      exact e.injective hje ▸ hj
    · intro h
      exact Finset.mem_map.mpr ⟨k, h, rfl⟩
  by_cases ha : k ∈ A <;> by_cases hc : k ∈ C <;> simp [g, mem, ha, hc, dist_comm]

theorem product_interval_cap {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, PseudoMetricSpace (Y i)]
    (put : ((i : ι) → Y i) → S)
    (hsq : ∀ x y, dist (put x) (put y)^2 = ∑ i, dist (x i) (y i)^2)
    (u : (i : ι) → Y i) (leg : (i : ι) → ℕ → Y i) (N : ι → ℕ)
    (a diam : ι → ℝ) (ha : ∀ i, 0 < a i)
    (start : ∀ i, dist (u i) (leg i 0) = a i)
    (step : ∀ i j, j < N i →
      dist (u i) (leg i (j+1)) ≤ dist (u i) (leg i j) + a i)
    (finish : ∀ i, diam i ≤ dist (u i) (leg i (N i)))
    (s D : ℝ) (hD : 1 ≤ D) (n B : ℕ) (hn : 16*D < (2:ℝ)^n) (hB : b ≤ 2^B)
    (I : Finset ι) (active : ∀ i ∈ I, a i ≤ s ∧ s ≤ 4*D*diam i) :
    I.card ≤ 6*(B*n) := by
  classical
  by_cases h0 : I = ∅
  · simp [h0]
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr h0
  have hs : 0 < s := (ha j).trans_le (active j hj).1
  have hden : 0 < 4*D := by linarith
  have half : 2*(s/(4*D)) ≤ s := by
    rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith only [mul_le_mul_of_nonneg_left hD hs.le, hs.le]
  have witness (i : ι) (hi : i ∈ I) :
      ∃ t ≤ N i, s/(4*D) ≤ dist (u i) (leg i t) ∧ dist (u i) (leg i t) ≤ s := by
    have hdia : s/(4*D) ≤ diam i := (div_le_iff₀ hden).mpr (by
      simpa only [mul_comm (diam i) (4*D)] using (active i hi).2)
    exact scale_witness (fun t => dist (u i) (leg i t)) (N i) (a i) (s/(4*D)) s
      (start i) (active i hi).1 half (step i) (hdia.trans (finish i))
  let t : Fin I.card ≃ ↥I := by simpa using (Fintype.equivFin ↥I).symm
  let e : Fin I.card ↪ ι := t.toEmbedding.trans
    ⟨fun i => i.val, fun _ _ he => Subtype.ext he⟩
  have he (k : Fin I.card) : e k ∈ I := (t k).property
  let v (i : ι) : Y i := if hi : i ∈ I then leg i (witness i hi).choose else u i
  have hleg (k : Fin I.card) : s/(4*D) ≤ dist (u (e k)) (v (e k)) ∧
      dist (u (e k)) (v (e k)) ≤ s := by
    simpa only [v, dif_pos (he k)] using (witness (e k) (he k)).choose_spec.2
  obtain ⟨p, hp⟩ := full_product_mixed_sq put hsq u v e
  apply mixed_scale_cap hb I.card n B hB p (p ∅) s D hs (by linarith) hn
  · intro A
    rw [hp]
    calc
      _ ≤ ∑ _k ∈ toggle A ∅, s^2 := Finset.sum_le_sum fun k _ =>
        pow_le_pow_left₀ dist_nonneg (hleg k).2 2
      _ = ((toggle A ∅).card : ℝ)*s^2 := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact_mod_cast (show (toggle A ∅).card ≤ I.card by
          simpa using Finset.card_le_card (Finset.subset_univ (toggle A ∅)))
  · intro A C _
    rw [hp]
    calc
      _ = ∑ _k ∈ toggle A C, (s/(4*D))^2 := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun k _ =>
        pow_le_pow_left₀ (div_nonneg hs.le hden.le) (hleg k).1 2

theorem factor_cover_of_retract {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    {Y : Type*} [PseudoMetricSpace Y] (j : Y → S) (p : S → Y)
    (hj : ∀ x y, dist (j x) (j y) = dist x y)
    (hp : ∀ u v, dist (p u) (p v) ≤ dist u v) (hid : ∀ y, p (j y) = y)
    (x : Y) (r : ℝ) (hr : 0 < r) :
    ∃ C : Finset Y, C.card ≤ b ∧
      ∀ y : Y, dist y x < r → ∃ z ∈ C, dist y z < r/2 := by
  classical
  obtain ⟨A, hA, hc⟩ := hb (j x) r hr
  refine ⟨A.image p, Finset.card_image_le.trans hA, ?_⟩
  intro y hy
  obtain ⟨c, hcA, hdist⟩ := hc (j y) (by rwa [hj])
  refine ⟨p c, Finset.mem_image.mpr ⟨c, hcA, rfl⟩, ?_⟩
  simpa only [hid] using (hp (j y) c).trans_lt hdist

end ProductFold
```
