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
  simp_rw [Finset.mul_sum]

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

/-- On `n = d+2` odd selector bits the terminal vote has only one
obstructing Fourier coefficient, the full parity. Split its active
antipodal pairs at a median on the parity-positive half. This cancels
that coefficient without searching over terminal truth tables. -/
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
  have powodd : (-1 : ℝ)^n = -1 := by
    obtain ⟨j, hj⟩ := hn
    rw [hj, pow_succ, pow_mul]
    norm_num
  have pflip (x) : parity (flip n x) = -parity x := by
    simp only [parity, flip_ch, Finset.card_univ, Fintype.card_fin, powodd, neg_one_mul]
  have pval (x : Cube (Fin n)) : parity x = 1 ∨ parity x = -1 := by
    have hsq : parity x * parity x = 1 := cut_char_self Finset.univ x
    have hf : (parity x - 1) * (parity x + 1) = 0 := by nlinarith only [hsq]
    rcases mul_eq_zero.mp hf with hh | hh
    · left; linarith
    · right; linarith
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

end
end ParityTerminal
```
