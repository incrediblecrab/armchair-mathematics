```lean
namespace QuadraticAtom

noncomputable def avg {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  (∑ x, f x) / (2 : ℝ)^n

noncomputable def hit (t : ℝ) : ℝ := if t = 0 then 1 else 0

noncomputable def slab (r t : ℝ) : ℝ :=
  if t < -r then 0 else if r < t then 0 else 1

private noncomputable def tri (r t : ℝ) : ℝ :=
  if t < -r then -1 else if r < t then 1 else 0

noncomputable def affine {n : ℕ} (a : Fin n → ℝ) (t : ℝ) (x : Cube n) : ℝ :=
  t + ∑ i, a i * cubeCoord x i

private theorem slabZero (t : ℝ) : slab 0 t = hit t := by
  rcases lt_trichotomy t 0 with h | h | h
  · simp [slab, hit, h, ne_of_lt h]
  · subst t
    norm_num [slab, hit]
  · simp [slab, hit, h, not_lt.mpr h.le, ne_of_gt h]

private theorem avgMono {n : ℕ} {f g : Cube n → ℝ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

private theorem avgConst (n : ℕ) (c : ℝ) : avg (fun _ : Cube n => c) = c := by
  simp [avg, Cube, nsmul_eq_mul]

private theorem avgScale {n : ℕ} (c : ℝ) (f : Cube n → ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  unfold avg
  rw [← Finset.mul_sum]
  ring

private theorem avgAdd {n : ℕ} (f g : Cube n → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

private theorem avgSub {n : ℕ} (f g : Cube n → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

private theorem avgSum {n : ℕ} {α : Type*} (S : Finset α) (f : α → Cube n → ℝ) :
    avg (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, avg (f i) := by
  simp only [avg, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_comm

private theorem avgSwap {n m : ℕ} (f : Cube n → Cube m → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg, div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem avgSquare {n : ℕ} (f : Cube n → ℝ) :
    (avg f)^2 ≤ avg (fun x => (f x)^2) := by
  let c := avg f
  have he (x : Cube n) : (f x-c)^2 = (f x)^2 - (2*c)*f x + c^2 := by ring
  have h := avgMono (f := fun _ : Cube n => (0 : ℝ)) (g := fun x => (f x-c)^2)
    (fun x => sq_nonneg _)
  simp_rw [he] at h
  rw [avgConst, avgAdd, avgSub, avgScale, avgConst] at h
  dsimp only [c] at h
  linarith only [h]

private theorem flipBack {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, h]

private theorem avgFlip {n : ℕ} (i : Fin n) (f : Cube n → ℝ) :
    avg (fun x => f (flipAt i x)) = avg f := by
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, flipBack i, flipBack i⟩
  unfold avg
  exact congrArg (fun t : ℝ => t/(2 : ℝ)^n) (e.sum_comp f)

private theorem coordFlip {n : ℕ} (i j : Fin n) (x : Cube n) :
    cubeCoord (flipAt i x) j = if j = i then -cubeCoord x j else cubeCoord x j := by
  by_cases h : j = i
  · subst j
    cases hx : x i <;> simp [cubeCoord, flipAt, hx]
  · simp [cubeCoord, flipAt, h]

private theorem orientBound {n : ℕ} (S : Finset (Fin n)) (w : Fin n → ℝ)
    (hw : ∀ i, w i = 1 ∨ w i = -1) (g : Cube n → ℝ)
    (hg : ∀ x, g x = -1 ∨ g x = 0 ∨ g x = 1) :
    avg (fun x => g x * ∑ i ∈ S, cubeCoord x i * w i) ≤ Real.sqrt S.card := by
  classical
  let φ (i : Fin n) (x : Cube n) := cubeCoord x i * w i
  let H (x : Cube n) := ∑ i ∈ S, φ i x
  have orth (i j : Fin n) : avg (fun x => φ i x * φ j x) = if j = i then 1 else 0 := by
    by_cases h : j = i
    · subst j
      rw [if_pos rfl]
      have h1 (x : Cube n) : φ i x * φ i x = 1 := by
        rcases hw i with ha | ha <;> cases hx : x i <;> norm_num [φ, cubeCoord, ha, hx]
      simp_rw [h1]
      exact avgConst n 1
    · rw [if_neg h]
      have he (x : Cube n) : φ i (flipAt i x) * φ j (flipAt i x) =
          (-1) * (φ i x * φ j x) := by
        simp [φ, coordFlip, h] <;> ring
      have hh := avgFlip i (fun x => φ i x * φ j x)
      change avg (fun x => φ i (flipAt i x) * φ j (flipAt i x)) = _ at hh
      simp_rw [he] at hh
      rw [avgScale] at hh
      linarith only [hh]
  have energy : avg (fun x => (H x)^2) = (S.card : ℝ) := by
    have hex (x : Cube n) : (H x)^2 = ∑ i ∈ S, ∑ j ∈ S, φ i x * φ j x := by
      simp only [H, pow_two, Finset.sum_mul, Finset.mul_sum] <;> exact Finset.sum_comm
    simp_rw [hex, avgSum, orth]
    calc
      _ = ∑ _i ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun i hi => by simp [hi]
      _ = _ := by simp
  by_cases hs : S = ∅
  · simp [hs, avg]
  have hc : (0 : ℝ) < S.card := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  let r := Real.sqrt (S.card : ℝ)
  have hr : 0 < r := Real.sqrt_pos.2 hc
  have hr2 : r^2 = (S.card : ℝ) := Real.sq_sqrt hc.le
  have hp (x : Cube n) : (2*r) * (g x * H x) ≤ (S.card : ℝ) + (H x)^2 := by
    rcases hg x with h | h | h <;> rw [h] <;>
      nlinarith only [hr2, sq_nonneg (H x+r), sq_nonneg (H x-r), sq_nonneg (H x), hc]
  have hm := avgMono hp
  rw [avgScale, avgAdd, avgConst, energy] at hm
  change avg (fun x => g x * H x) ≤ r
  apply (mul_le_mul_iff_of_pos_left (show 0 < 2*r by positivity)).mp
  nlinarith only [hm, hr2]

set_option maxHeartbeats 4000000 in
private theorem slabPair (r u v a c : ℝ) (hr : 0 ≤ r) (hc : c = 1 ∨ c = -1)
    (hd : u-v = 2*a*c) :
    slab r u + slab r v ≤ tri r u * (c * thresholdSign a) -
      tri r v * (c * thresholdSign a) + 2 * slab r a := by
  rcases hc with rfl | rfl <;> unfold slab tri thresholdSign <;>
    split_ifs <;> norm_num at * <;> linarith

theorem affineSlab {n : ℕ} (a : Fin n → ℝ) (t : ℝ) (S : Finset (Fin n))
    (r : ℝ) (hr : 0 ≤ r) :
    (S.card : ℝ) * avg (fun x => slab r (affine a t x)) ≤
      Real.sqrt S.card + ∑ i ∈ S, slab r (a i) := by
  classical
  let q := affine a t
  let V (i : Fin n) (x : Cube n) := tri r (q x) * (cubeCoord x i * thresholdSign (a i))
  have diff (i : Fin n) (x : Cube n) :
      q x - q (flipAt i x) = 2 * a i * cubeCoord x i := by
    have term (j : Fin n) : a j * cubeCoord (flipAt i x) j =
        a j * cubeCoord x j - (if j = i then 2 * a j * cubeCoord x j else 0) := by
      rw [coordFlip]
      split_ifs <;> ring
    simp only [q, affine, term, Finset.sum_sub_distrib]
    simp <;> ring
  have per (i : Fin n) : avg (fun x => slab r (q x)) ≤ avg (V i) + slab r (a i) := by
    have hp (x : Cube n) :
        slab r (q x) + slab r (q (flipAt i x)) ≤
          (V i x + V i (flipAt i x)) + 2 * slab r (a i) := by
      have hc : cubeCoord x i = 1 ∨ cubeCoord x i = -1 := by
        cases hx : x i <;> simp [cubeCoord, hx]
      have h := slabPair r (q x) (q (flipAt i x)) (a i) (cubeCoord x i) hr hc (diff i x)
      have hn : cubeCoord (flipAt i x) i = -cubeCoord x i := by simp [coordFlip]
      simp only [V, hn]
      linarith only [h]
    have h := avgMono hp
    rw [avgAdd (fun x => slab r (q x)) (fun x => slab r (q (flipAt i x))),
      avgFlip i (fun x => slab r (q x)),
      avgAdd (fun x => V i x + V i (flipAt i x)) (fun _ => 2 * slab r (a i)),
      avgAdd (V i) (fun x => V i (flipAt i x)), avgFlip i (V i), avgConst] at h
    linarith only [h]
  have hw (i : Fin n) : thresholdSign (a i) = 1 ∨ thresholdSign (a i) = -1 := by
    unfold thresholdSign
    split_ifs <;> simp
  have hg (x : Cube n) : tri r (q x) = -1 ∨ tri r (q x) = 0 ∨ tri r (q x) = 1 := by
    unfold tri
    split_ifs <;> simp
  calc
    _ = ∑ _i ∈ S, avg (fun x => slab r (q x)) := by
      simp only [Finset.sum_const, nsmul_eq_mul, q]
    _ ≤ ∑ i ∈ S, (avg (V i) + slab r (a i)) := Finset.sum_le_sum fun i _ => per i
    _ = avg (fun x => tri r (q x) * ∑ i ∈ S, cubeCoord x i * thresholdSign (a i)) +
        ∑ i ∈ S, slab r (a i) := by
      rw [Finset.sum_add_distrib, ← avgSum S V]
      simp only [V, Finset.mul_sum]
    _ ≤ _ := add_le_add (orientBound S _ hw _ hg) le_rfl

theorem affineAtom {n : ℕ} (a : Fin n → ℝ) (t : ℝ) (S : Finset (Fin n)) :
    (S.card : ℝ) * avg (fun x => hit (affine a t x)) ≤
      Real.sqrt S.card + ∑ i ∈ S, hit (a i) := by
  simpa only [slabZero] using affineSlab a t S 0 le_rfl

private theorem collisionSlab {n m : ℕ} (r : ℝ) (v : Cube n → Cube m → ℝ) :
    (avg (fun x => avg (fun y => slab r (v x y))))^2 ≤
      avg (fun z => avg (fun y => avg (fun x => slab (2*r) (v x y - v x z)))) := by
  have pt (x : Cube n) (z y : Cube m) :
      slab r (v x z) * slab r (v x y) ≤ slab (2*r) (v x y - v x z) := by
    unfold slab
    split_ifs <;> norm_num at * <;> linarith
  calc
    _ ≤ avg (fun x => (avg (fun y => slab r (v x y)))^2) := avgSquare _
    _ = avg (fun x => avg (fun z => avg (fun y => slab r (v x z) * slab r (v x y)))) := by
      apply congrArg avg
      funext x
      simp_rw [avgScale]
      let c := avg (fun y => slab r (v x y))
      change c^2 = avg (fun z => slab r (v x z) * c)
      simp_rw [mul_comm (slab r (v x _)) c]
      rw [avgScale]
      ring
    _ ≤ avg (fun x => avg (fun z => avg (fun y => slab (2*r) (v x y - v x z)))) :=
      avgMono fun x => avgMono fun z => avgMono fun y => pt x z y
    _ = _ := by
      rw [avgSwap (fun x z => avg (fun y => slab (2*r) (v x y - v x z)))]
      apply congrArg avg
      funext z
      exact avgSwap _

theorem denseBlockSmallBall {n m : ℕ} (r : ℝ) (hr : 0 ≤ r)
    (A : Cube n → ℝ) (B : Cube m → ℝ)
    (M : Fin n → Fin m → ℝ) (S : Finset (Fin n)) (T : Fin n → Finset (Fin m))
    (hT : ∀ i ∈ S, (T i).Nonempty)
    (hM : ∀ i ∈ S, ∀ j ∈ T i, 2*r < |M i j|) :
    (S.card : ℝ) * (avg (fun x => avg (fun y => slab r
      (A x + B y + ∑ i, (∑ j, M i j * cubeCoord y j) * cubeCoord x i))))^2 ≤
    Real.sqrt S.card + ∑ i ∈ S, Real.sqrt (T i).card / ((T i).card : ℝ) := by
  classical
  let row (i : Fin n) (y : Cube m) := ∑ j, M i j * cubeCoord y j
  let v (x : Cube n) (y : Cube m) := A x + B y + ∑ i, row i y * cubeCoord x i
  have hd (x : Cube n) (y z : Cube m) :
      v x y - v x z = affine (fun i => row i y - row i z) (B y - B z) x := by
    simp only [v, affine, sub_mul, Finset.sum_sub_distrib]
    ring
  have rows (z : Cube m) (i : Fin n) (hi : i ∈ S) :
      avg (fun y => slab (2*r) (row i y - row i z)) ≤
        Real.sqrt (T i).card / ((T i).card : ℝ) := by
    have h := affineSlab (M i) (-row i z) (T i) (2*r) (by linarith)
    have hsum : (∑ j ∈ T i, slab (2*r) (M i j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hh := hM i hi j hj
      rcases le_total 0 (M i j) with hp | hn
      · rw [abs_of_nonneg hp] at hh
        simp [slab, hh]
      · rw [abs_of_nonpos hn] at hh
        have hlt : M i j < -(2*r) := by linarith
        simp [slab, hlt]
    rw [hsum, add_zero] at h
    have he (y : Cube m) : affine (M i) (-row i z) y = row i y - row i z := by
      change -row i z + row i y = _
      ring
    simp_rw [he] at h
    apply (le_div_iff₀ (show (0 : ℝ) < (T i).card by
      exact_mod_cast Finset.card_pos.mpr (hT i hi))).mpr
    simpa only [mul_comm] using h
  let K := Real.sqrt S.card + ∑ i ∈ S, Real.sqrt (T i).card / ((T i).card : ℝ)
  have cond (z : Cube m) :
      avg (fun y => (S.card : ℝ) * avg (fun x => slab (2*r) (v x y - v x z))) ≤ K := by
    have h (y : Cube m) := affineSlab (fun i => row i y - row i z) (B y-B z) S
      (2*r) (by linarith)
    calc
      _ ≤ avg (fun y => Real.sqrt S.card + ∑ i ∈ S, slab (2*r) (row i y-row i z)) := by
        apply avgMono
        intro y
        simpa only [hd] using h y
      _ ≤ K := by
        rw [avgAdd, avgConst, avgSum]
        exact add_le_add le_rfl (Finset.sum_le_sum (fun i hi => rows z i hi))
  change (S.card : ℝ) * (avg (fun x => avg (fun y => slab r (v x y))))^2 ≤ K
  calc
    _ ≤ (S.card : ℝ) * avg (fun z => avg (fun y => avg (fun x => slab (2*r) (v x y-v x z)))) :=
      mul_le_mul_of_nonneg_left (collisionSlab r v) (by positivity)
    _ = avg (fun z => avg (fun y => (S.card : ℝ) * avg (fun x => slab (2*r) (v x y-v x z)))) := by
      simp_rw [avgScale]
    _ ≤ avg (fun _ : Cube m => K) := avgMono cond
    _ = K := avgConst m K

theorem denseBlockAtom {n m : ℕ} (A : Cube n → ℝ) (B : Cube m → ℝ)
    (M : Fin n → Fin m → ℝ) (S : Finset (Fin n)) (T : Fin n → Finset (Fin m))
    (hT : ∀ i ∈ S, (T i).Nonempty)
    (hM : ∀ i ∈ S, ∀ j ∈ T i, M i j ≠ 0) :
    (S.card : ℝ) * (avg (fun x => avg (fun y => hit
      (A x + B y + ∑ i, (∑ j, M i j * cubeCoord y j) * cubeCoord x i))))^2 ≤
    Real.sqrt S.card + ∑ i ∈ S, Real.sqrt (T i).card / ((T i).card : ℝ) := by
  have h : ∀ i ∈ S, ∀ j ∈ T i, 2*(0:ℝ) < |M i j| := by
    intro i hi j hj
    simpa only [mul_zero] using abs_pos.mpr (hM i hi j hj)
  simpa only [slabZero] using denseBlockSmallBall 0 le_rfl A B M S T hT h

/-- Split a clique of `2*k` quadratic variables into two halves. Outside variables
`z` change the within-half terms but not the cross coefficients. Thus a slab of
mass `δ` forces `k * δ^4 ≤ 4` if every cross coefficient exceeds twice its radius. -/
theorem completeBlockSmallBall {k l : ℕ} (r : ℝ) (hr : 0 ≤ r)
    (A B : Cube l → Cube k → ℝ) (M : Fin k → Fin k → ℝ)
    (hM : ∀ i j, 2*r < |M i j|) :
    (k : ℝ) * (avg (fun z => avg (fun x => avg (fun y => slab r
      (A z x + B z y + ∑ i, (∑ j, M i j * cubeCoord y j) * cubeCoord x i)))))^4 ≤ 4 := by
  classical
  by_cases hk0 : k = 0
  · subst k
    rw [Nat.cast_zero, zero_mul]
    norm_num
  have hk : 0 < k := Nat.pos_of_ne_zero hk0
  have hR : (0 : ℝ) < k := by exact_mod_cast hk
  let μ (z : Cube l) := avg (fun x => avg (fun y => slab r
    (A z x + B z y + ∑ i, (∑ j, M i j * cubeCoord y j) * cubeCoord x i)))
  have cert (z : Cube l) : (k : ℝ) * (μ z)^2 ≤ Real.sqrt k + Real.sqrt k := by
    have H := denseBlockSmallBall r hr (A z) (B z) M Finset.univ (fun _ => Finset.univ)
      (fun _ _ => ⟨⟨0,hk⟩, Finset.mem_univ _⟩) (fun i _ j _ => hM i j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
    have he : (k : ℝ) * (Real.sqrt (k : ℝ) / (k : ℝ)) = Real.sqrt k := by
      field_simp [hR.ne']
    rw [he] at H
    exact H
  have main : (k : ℝ) * (avg μ)^2 ≤ Real.sqrt k + Real.sqrt k := by
    calc
      _ ≤ (k : ℝ) * avg (fun z => (μ z)^2) := mul_le_mul_of_nonneg_left (avgSquare μ) hR.le
      _ = avg (fun z => (k : ℝ) * (μ z)^2) := (avgScale _ _).symm
      _ ≤ avg (fun _ : Cube l => Real.sqrt k + Real.sqrt k) := avgMono cert
      _ = _ := avgConst l _
  have hs := mul_le_mul main main (show 0 ≤ (k : ℝ) * (avg μ)^2 by positivity)
    (show 0 ≤ Real.sqrt (k : ℝ) + Real.sqrt k by positivity)
  change (k : ℝ) * (avg μ)^4 ≤ 4
  apply (mul_le_mul_iff_of_pos_left hR).mp
  nlinarith only [hs, Real.sq_sqrt hR.le]

end QuadraticAtom
```
