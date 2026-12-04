```lean
namespace ParityTerminal

noncomputable section

def score {n : ℕ} (x : Cube (Fin n)) : ℝ := ∑ i, sign (x i)

def parity {n : ℕ} (x : Cube (Fin n)) : ℝ := character Finset.univ x

def reps {n : ℕ} (h : Cube (Fin n) → ℝ) : Finset (Cube (Fin n)) := by
  classical
  exact Finset.univ.filter fun x => h x = 0 ∧ parity x = 1

private def flip (n : ℕ) : Cube (Fin n) ≃ Cube (Fin n) where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private theorem flip_ch {n : ℕ} (s : Finset (Fin n)) (x : Cube (Fin n)) :
    character s (flip n x) = (-1 : ℝ)^s.card * character s x := by
  have h (i : Fin n) : sign (flip n x i) = (-1 : ℝ) * sign (x i) := by
    cases e : x i <;> norm_num [flip, sign, e]
  simp only [character, h, Finset.prod_mul_distrib, Finset.prod_const]

private theorem flip_score {n : ℕ} (x : Cube (Fin n)) :
    score (flip n x) = -score x := by
  have h (i : Fin n) : sign (flip n x i) = -sign (x i) := by
    cases e : x i <;> norm_num [flip, sign, e]
  simp only [score, h, Finset.sum_neg_distrib]

private theorem odd_degree_drop {n : ℕ} (hn : Odd n) (v : Cube (Fin n) → ℝ)
    (hv : ∀ x, v (flip n x) = -v x) (htop : fourierCoeff v Finset.univ = 0) :
    fourierDegree v ≤ n-2 := by
  classical
  apply Finset.sup_le
  intro s hs
  have hnz := (Finset.mem_filter.mp hs).2
  have hle : s.card ≤ n := by simpa using s.card_le_univ
  by_contra! hbig
  by_cases heq : s.card = n
  · have hsU : s = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by simpa using heq.ge)
    exact hnz (hsU ▸ htop)
  obtain ⟨j, hj⟩ := hn
  have hcard : s.card = j+j := by omega
  have hp : (-1 : ℝ)^s.card = 1 := by
    rw [hcard, pow_add, ← mul_pow]
    norm_num
  let G (x : Cube (Fin n)) := v x * character s x
  have hG (x) : G (flip n x) = -G x := by simp [G, hv, flip_ch, hp]
  have hsum := (flip n).sum_comp G
  simp_rw [hG, Finset.sum_neg_distrib] at hsum
  have hz : (∑ x, G x) = 0 := by linarith only [hsum]
  apply hnz
  rw [coeffAvg (inferInstance : Fintype (Cube (Fin n))), average]
  change _ * (∑ x, G x) = 0
  rw [hz, mul_zero]

private theorem singleton_score {n : ℕ} (v : Cube (Fin n) → ℝ) :
    singletonSum v = average (fun x => v x * score x) := by
  classical
  unfold singletonSum
  simp only [coeffAvg (inferInstance : Fintype (Cube (Fin n))), average,
    character, Finset.prod_singleton, score, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem extend_half {α : Type*} [DecidableEq α] (L U : Finset α) (k : ℕ)
    (hLU : L ⊆ U) (hl : L.card ≤ k) (hu : k ≤ U.card) :
    ∃ A : Finset α, L ⊆ A ∧ A ⊆ U ∧ A.card = k := by
  have room : k-L.card ≤ (U \ L).card := by
    rw [Finset.card_sdiff_of_subset hLU]
    omega
  obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq room
  have hd : Disjoint L B := Finset.disjoint_left.mpr fun x hx hb =>
    (Finset.mem_sdiff.mp (hB hb)).2 hx
  refine ⟨L ∪ B, Finset.subset_union_left, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hLU hx
    · exact (Finset.mem_sdiff.mp (hB hx)).1
  · rw [Finset.card_union_of_disjoint hd, hBc]
    omega

private theorem chval {n : ℕ} (s : Finset (Fin n)) (x : Cube (Fin n)) :
    character s x = 1 ∨ character s x = -1 := by
  have hsq := cut_char_self s x
  have hf : (character s x - 1) * (character s x + 1) = 0 := by nlinarith only [hsq]
  rcases mul_eq_zero.mp hf with hh | hh
  · left; linarith only [hh]
  · right; linarith only [hh]

private theorem flip_parity {n : ℕ} (hn : Odd n) (x : Cube (Fin n)) :
    parity (flip n x) = -parity x := by
  have powodd : (-1 : ℝ)^n = -1 := by
    obtain ⟨j, hj⟩ := hn
    rw [hj, pow_succ, pow_mul]
    norm_num
  simp only [parity, flip_ch, Finset.card_univ, Fintype.card_fin, powodd, neg_one_mul]

theorem median_terminal {n : ℕ} (hn : Odd n) (h : Cube (Fin n) → ℝ)
    (he : ∀ x, h (fun i => !(x i)) = h x) (k : ℕ) (t : ℝ)
    (hcount : (reps h).card = 2*k)
    (hlo : ((reps h).filter (fun x => t < score x)).card ≤ k)
    (hhi : k ≤ ((reps h).filter (fun x => t ≤ score x)).card) :
    ∃ v : Cube (Fin n) → ℝ,
      (∀ x, v (fun i => !(x i)) = -v x) ∧
      (∀ x, (v x)^2 = if h x = 0 then 1 else 0) ∧
      fourierDegree v ≤ n-2 ∧
      singletonSum v =
        average (fun x => if h x = 0 then |score x - t * parity x| else 0) := by
  classical
  let I := reps h
  let L := I.filter fun x => t < score x
  let U := I.filter fun x => t ≤ score x
  have hLU : L ⊆ U := by
    intro x hx
    obtain ⟨hi, ht⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hi, ht.le⟩
  obtain ⟨A, hLA, hAU, hAc⟩ := extend_half L U k hLU hlo hhi
  have hAI : A ⊆ I := fun _ hx => (Finset.mem_filter.mp (hAU hx)).1
  have hI (x) : x ∈ I ↔ h x = 0 ∧ parity x = 1 := by simp [I, reps]
  let b (x : Cube (Fin n)) : ℝ :=
    (if x ∈ A then 2 else 0) - (if x ∈ I then 1 else 0)
  have bout {x} (hx : x ∉ I) : b x = 0 := by
    have ha : x ∉ A := fun hxa => hx (hAI hxa)
    simp [b, hx, ha]
  have bs : (∑ x, b x) = 0 := by
    have hfilter (T : Finset (Cube (Fin n))) :
        Finset.univ.filter (fun x => x ∈ T) = T := by ext; simp
    simp only [b, Finset.sum_sub_distrib, ← Finset.sum_filter, hfilter,
      Finset.sum_const, nsmul_eq_mul, hAc, show I.card = 2*k from hcount,
      Nat.cast_mul, Nat.cast_ofNat]
    ring
  have pflip := flip_parity hn
  have pval (x : Cube (Fin n)) : parity x = 1 ∨ parity x = -1 := chval Finset.univ x
  have hflip (x) : h (flip n x) = h x := he x
  let v (x : Cube (Fin n)) := b x - b (flip n x)
  have vv (x) : v (flip n x) = -v x := by
    have ee : flip n (flip n x) = x := (flip n).left_inv x
    simp only [v, ee, neg_sub]
  have vb (x) (hx : parity x = 1) : b (flip n x) = 0 := by
    apply bout
    intro hi
    have := ((hI _).mp hi).2
    rw [pflip, hx] at this
    norm_num at this
  have vsum (x) : v x * parity x = b x + b (flip n x) := by
    rcases pval x with hp | hp
    · simp [v, hp, vb x hp]
    · have hbx : b x = 0 := by
        apply bout
        intro hi
        linarith only [((hI _).mp hi).2, hp]
      simp [v, hp, hbx]
  have zsum : (∑ x, v x * parity x) = 0 := by
    simp only [vsum, Finset.sum_add_distrib, (flip n).sum_comp b, bs, add_zero]
  have ztop : fourierCoeff v Finset.univ = 0 := by
    rw [coeffAvg (inferInstance : Fintype (Cube (Fin n))), average]
    change _ * (∑ x, v x * parity x) = 0
    rw [zsum, mul_zero]
  let w (x : Cube (Fin n)) := score x - t * parity x
  have wflip (x) : w (flip n x) = -w x := by
    dsimp only [w]
    rw [flip_score, pflip]
    ring
  have poscase (x) (hp : parity x = 1) :
      (v x)^2 = (if h x = 0 then 1 else 0) ∧
      v x * w x = (if h x = 0 then |w x| else 0) := by
    have hv : v x = b x := by simp [v, vb x hp]
    have hw : w x = score x - t := by simp [w, hp]
    by_cases hz : h x = 0
    · have hi := (hI x).mpr ⟨hz, hp⟩
      by_cases ha : x ∈ A
      · have ht : t ≤ score x := (Finset.mem_filter.mp (hAU ha)).2
        norm_num [hv, b, hi, ha, hz, hw, abs_of_nonneg (sub_nonneg.mpr ht)]
      · have ht : score x ≤ t := le_of_not_gt fun hgt =>
          ha (hLA (Finset.mem_filter.mpr ⟨hi, hgt⟩))
        norm_num [hv, b, hi, ha, hz, hw, abs_of_nonpos (sub_nonpos.mpr ht)]
    · have hi : x ∉ I := fun hx => hz ((hI x).mp hx).1
      simp [hv, bout hi, hz]
  have allcase (x) :
      (v x)^2 = (if h x = 0 then 1 else 0) ∧
      v x * w x = (if h x = 0 then |w x| else 0) := by
    rcases pval x with hp | hp
    · exact poscase x hp
    · have hp' : parity (flip n x) = 1 := by rw [pflip, hp]; norm_num
      simpa only [vv, wflip, hflip, neg_sq, neg_mul_neg, abs_neg] using
        poscase (flip n x) hp'
  refine ⟨v, vv, fun x => (allcase x).1, odd_degree_drop hn v vv ztop, ?_⟩
  have pt (x) : v x * score x =
      (if h x = 0 then |w x| else 0) + t * (v x * parity x) := by
    rw [← (allcase x).2]
    dsimp only [w]
    ring
  rw [singleton_score, average, average]
  change _ * (∑ x, v x * score x) = _ * (∑ x, if h x = 0 then |w x| else 0)
  simp_rw [pt, Finset.sum_add_distrib, ← Finset.mul_sum, zsum, mul_zero, add_zero]

private theorem high_sum_zero {n : ℕ} (f : Cube (Fin n) → ℝ) (s : Finset (Fin n))
    (hd : fourierDegree f < s.card) : ∑ x, f x * character s x = 0 := by
  classical
  have hz : fourierCoeff f s = 0 := by
    by_contra h
    exact (not_le_of_gt hd) (Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  rw [coeffAvg (inferInstance : Fintype (Cube (Fin n))), average] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

/-- The median split has no divisibility precondition to check for a ternary
router of the permitted degree. The character missing one coordinate is
even under the antipodal map and is orthogonal to both `1` and `h`. -/
theorem even_free_count {n : ℕ} (hn : Odd n) (hn₃ : 3 ≤ n)
    (h : Cube (Fin n) → ℝ) (he : ∀ x, h (fun i => !(x i)) = h x)
    (ht : ∀ x, h x = -1 ∨ h x = 0 ∨ h x = 1) (hd : fourierDegree h ≤ n-2) :
    Even (reps h).card := by
  classical
  let i : Fin n := ⟨0, by omega⟩
  let s : Finset (Fin n) := Finset.univ.erase i
  have hc : s.card + 1 = n := by
    simpa [s] using Finset.card_erase_add_one (Finset.mem_univ i)
  have hne : (∅ : Finset (Fin n)) ≠ s := by
    intro e
    rw [← e, Finset.card_empty] at hc
    omega
  have z₁ : (∑ x, character s x) = 0 := by
    have hz := pack_coeff_ch (∅ : Finset (Fin n)) s
    rw [if_neg hne, coeffAvg (inferInstance : Fintype (Cube (Fin n))), average] at hz
    have H := (mul_eq_zero.mp hz).resolve_left (by positivity)
    simpa only [character, Finset.prod_empty, one_mul] using H
  have z₂ := high_sum_zero h s (by omega)
  let G (x : Cube (Fin n)) := (1-h x) * character s x
  have zG : ∑ x, G x = 0 := by
    simp only [G, sub_mul, one_mul, Finset.sum_sub_distrib, z₁, z₂, sub_self]
  have hp : (-1 : ℝ)^s.card = 1 := by
    obtain ⟨j, hj⟩ := hn
    rw [show s.card = j+j by omega, pow_add, ← mul_pow]
    norm_num
  have evenG (x) : G (flip n x) = G x := by
    have hh : h (flip n x) = h x := he x
    simp only [G, hh, flip_ch, hp, one_mul]
  let p (x : Cube (Fin n)) := if parity x = 1 then G x else 0
  have pair (x) : p x + p (flip n x) = G x := by
    have hv : parity x = 1 ∨ parity x = -1 := chval Finset.univ x
    rcases hv with hx | hx <;> norm_num [p, flip_parity hn, hx, evenG]
  have zp : ∑ x, p x = 0 := by
    have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => pair x)
    rw [Finset.sum_add_distrib, (flip n).sum_comp p, zG] at H
    linarith only [H]
  have cert (x : Cube (Fin n)) : ∃ z : ℤ,
      (if x ∈ reps h then (1 : ℝ) else 0) = p x + 2*(z : ℝ) := by
    by_cases hx : parity x = 1
    · rcases ht x with hh | hh | hh <;> rcases chval s x with hs | hs
      · exact ⟨-1, by norm_num [p, G, reps, hx, hh, hs]⟩
      · exact ⟨1, by norm_num [p, G, reps, hx, hh, hs]⟩
      · exact ⟨0, by norm_num [p, G, reps, hx, hh, hs]⟩
      · exact ⟨1, by norm_num [p, G, reps, hx, hh, hs]⟩
      · exact ⟨0, by norm_num [p, G, reps, hx, hh, hs]⟩
      · exact ⟨0, by norm_num [p, G, reps, hx, hh, hs]⟩
    · exact ⟨0, by simp [p, reps, hx]⟩
  choose z hz using cert
  have hr : ((reps h).card : ℝ) = 2 * ∑ x, (z x : ℝ) := calc
    _ = ∑ x, if x ∈ reps h then (1 : ℝ) else 0 := by
      have hf : Finset.univ.filter (fun x => x ∈ reps h) = reps h := by ext; simp
      simp only [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ x, (p x + 2*(z x : ℝ)) := Finset.sum_congr rfl fun x _ => hz x
    _ = _ := by rw [Finset.sum_add_distrib, zp, zero_add, ← Finset.mul_sum]
  have hi : ((reps h).card : ℤ) = 2 * ∑ x, z x := by exact_mod_cast hr
  exact ⟨(∑ x, z x).toNat, by omega⟩

private theorem finite_cut {α : Type*} (I : Finset α) (f : α → ℝ) (k : ℕ)
    (hk : k ≤ I.card) :
    ∃ t : ℝ, (I.filter (fun x => t < f x)).card ≤ k ∧
      k ≤ (I.filter (fun x => t ≤ f x)).card := by
  classical
  by_cases hI : I.Nonempty
  · obtain ⟨a, ha, ham⟩ := Finset.exists_min_image I f hI
    let J := I.filter fun x => k ≤ (I.filter fun y => f x ≤ f y).card
    have hfa : (I.filter fun y => f a ≤ f y) = I := by
      ext y
      exact ⟨fun hh => (Finset.mem_filter.mp hh).1,
        fun hh => Finset.mem_filter.mpr ⟨hh, ham y hh⟩⟩
    have hJ : J.Nonempty :=
      ⟨a, Finset.mem_filter.mpr ⟨ha, by simpa only [hfa] using hk⟩⟩
    obtain ⟨x, hx, hxm⟩ := Finset.exists_max_image J f hJ
    refine ⟨f x, ?_, (Finset.mem_filter.mp hx).2⟩
    let T := I.filter fun y => f x < f y
    change T.card ≤ k
    by_contra! hbig
    obtain ⟨y, hy, hym⟩ := Finset.exists_min_image T f
      (Finset.card_pos.mp (show 0 < T.card by omega))
    have hsub : T ⊆ I.filter (fun j => f y ≤ f j) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, hym j hj⟩
    have hyJ : y ∈ J := Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hy).1, hbig.le.trans (Finset.card_le_card hsub)⟩
    exact (not_lt_of_ge (hxm y hyJ)) (Finset.mem_filter.mp hy).2
  · have hn : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    subst I
    exact ⟨0, by simp, by simpa using hk⟩

private theorem terminal_upper {n : ℕ} (hn : 3 ≤ n) (h u : Cube (Fin n) → ℝ)
    (hu : ∀ x, (u x)^2 = if h x = 0 then 1 else 0)
    (hd : fourierDegree u ≤ n-2) (t : ℝ) :
    singletonSum u ≤ average (fun x => if h x = 0 then |score x - t * parity x| else 0) := by
  classical
  have hd' : fourierDegree u < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hz : (∑ x, u x * parity x) = 0 := high_sum_zero u Finset.univ hd'
  have pt (x) : u x * (score x - t * parity x) ≤
      (if h x = 0 then |score x - t * parity x| else 0) := by
    have H := hu x
    by_cases hh : h x = 0
    · rw [if_pos hh] at H ⊢
      have hf : (u x - 1)*(u x + 1) = 0 := by nlinarith only [H]
      rcases mul_eq_zero.mp hf with he | he
      · rw [show u x = 1 by linarith only [he], one_mul]
        exact le_abs_self _
      · rw [show u x = -1 by linarith only [he], neg_one_mul]
        simpa only [abs_neg] using le_abs_self (-(score x - t * parity x))
    · rw [if_neg hh] at H ⊢
      rw [pow_two] at H
      rcases mul_eq_zero.mp H with he | he <;> simp [he]
  have dsum : (∑ x, u x * (score x - t * parity x)) = ∑ x, u x * score x := by
    have he (x) : u x * (score x - t * parity x) =
        u x * score x - t * (u x * parity x) := by ring
    simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, hz, mul_zero, sub_zero]
  rw [singleton_score, average, average]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← dsum]
  exact Finset.sum_le_sum fun x _ => pt x

/-- For a fixed even ternary router on `d+2` odd inputs, this gives the
exact best terminal contribution. Competitors need not be antipodal. -/
theorem optimal_terminal {n : ℕ} (hn : Odd n) (hn₃ : 3 ≤ n)
    (h : Cube (Fin n) → ℝ) (he : ∀ x, h (fun i => !(x i)) = h x)
    (ht : ∀ x, h x = -1 ∨ h x = 0 ∨ h x = 1) (hd : fourierDegree h ≤ n-2) :
    ∃ (t : ℝ) (v : Cube (Fin n) → ℝ),
      (∀ x, v (fun i => !(x i)) = -v x) ∧
      (∀ x, (v x)^2 = if h x = 0 then 1 else 0) ∧
      fourierDegree v ≤ n-2 ∧
      singletonSum v = average (fun x => if h x = 0 then |score x - t * parity x| else 0) ∧
      ∀ u : Cube (Fin n) → ℝ, (∀ x, (u x)^2 = if h x = 0 then 1 else 0) →
        fourierDegree u ≤ n-2 → singletonSum u ≤ singletonSum v := by
  obtain ⟨k, hk⟩ := even_free_count hn hn₃ h he ht hd
  have hcard : (reps h).card = 2*k := by omega
  obtain ⟨t, hlo, hhi⟩ := finite_cut (reps h) score k (by omega)
  obtain ⟨v, hv, hs, hdv, hl⟩ := median_terminal hn h he k t hcard hlo hhi
  refine ⟨t, v, hv, hs, hdv, hl, ?_⟩
  intro u hu hud
  rw [hl]
  exact terminal_upper hn₃ h u hu hud t

end
end ParityTerminal
```
