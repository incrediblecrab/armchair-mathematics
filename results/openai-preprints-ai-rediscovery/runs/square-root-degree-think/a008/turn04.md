```lean
namespace SwingBand

open Polynomial
open scoped Polynomial

private def hits {ι : Type*} (B : Finset ι) (o x : Cube ι) : ℕ :=
  (B.filter fun i => x i = o i).card

private def misses {ι : Type*} (B : Finset ι) (o x : Cube ι) : ℕ :=
  (B.filter fun i => x i ≠ o i).card

private theorem counts {ι : Type*} (B : Finset ι) (o x : Cube ι) :
    hits B o x + misses B o x = B.card := by
  classical
  have count (p : ι → Prop) [DecidablePred p] :
      (∑ i ∈ B, if p i then (1 : ℕ) else 0) = (B.filter p).card := by
    rw [← Finset.sum_filter]
    simp
  unfold hits misses
  rw [← count, ← count, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i ∈ B, (1 : ℕ) := Finset.sum_congr rfl fun i _ => by
      by_cases h : x i = o i <;> simp [h]
    _ = _ := by simp

private theorem prod_identity {ι : Type*} (B : Finset ι) (o x : Cube ι) :
    (1+X : ℝ[X])^(hits B o x) * (1-X : ℝ[X])^(misses B o x) =
      ∑ t ∈ B.powerset, C (character t o * character t x) * X^t.card := by
  classical
  calc
    _ = ∏ i ∈ B, ((if x i = o i then (1+X : ℝ[X]) else 1) *
        (if x i ≠ o i then (1-X : ℝ[X]) else 1)) := by
      simp only [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
        hits, misses]
    _ = ∏ i ∈ B, (1 + C (sign (o i) * sign (x i)) * X) := by
      apply Finset.prod_congr rfl
      intro i _
      cases h : x i <;> cases e : o i <;> simp [sign,h,e] <;> ring
    _ = _ := by
      rw [Finset.prod_one_add]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, Finset.prod_mul_distrib]
      rfl

private theorem deg_sum {α : Type*} (B : Finset α) (p : α → ℝ[X]) (d : ℕ)
    (h : ∀ x ∈ B, (p x).natDegree ≤ d) :
    (∑ x ∈ B, p x).natDegree ≤ d := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a B ha ih =>
    rw [Finset.sum_insert ha]
    exact (natDegree_add_le _ _).trans (max_le (h a (by simp))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx)))

/-- If the mean is nonzero and the function vanishes on the first `k` layers
at both ends of a coordinate face (even after averaging the other bits),
its Fourier expansion on those coordinates needs degree at least `2*k`.
The hypothesis here uses pointwise vanishing; no Booleanity is required. -/
theorem two_gaps {ι : Type*} [Fintype ι] (g : Cube ι → ℝ)
    (B : Finset ι) (o : Cube ι) (k d : ℕ)
    (hn : (∑ x, g x) ≠ 0)
    (hg : ∀ x, g x ≠ 0 →
      k ≤ (B.filter fun i => x i = o i).card ∧ k ≤ (B.filter fun i => x i ≠ o i).card)
    (hd : ∀ t ⊆ B, d < t.card → (∑ x, g x * character t x) = 0) :
    2*k ≤ d := by
  classical
  let H : ℝ[X] := 1+X
  let M : ℝ[X] := 1-X
  let Q : ℝ[X] := ∑ x, C (g x) * (H^(hits B o x) * M^(misses B o x))
  let a (t : Finset ι) := ∑ x, g x * character t x
  have hQ : Q = ∑ t ∈ B.powerset, C (character t o * a t) * X^t.card := by
    dsimp only [Q,H,M]
    simp_rw [prod_identity, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    dsimp only [a]
    rw [Finset.mul_sum, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    simp only [map_mul]
    ring
  have hdeg : Q.natDegree ≤ d := by
    rw [hQ]
    apply deg_sum
    intro t ht
    by_cases h : d < t.card
    · simp [a,hd t (Finset.mem_powerset.mp ht) h]
    · exact (natDegree_mul_le _ _).trans (by simpa using Nat.le_of_not_gt h)
  have hnQ : Q ≠ 0 := by
    intro he
    have hh := congrArg (evalRingHom (0 : ℝ)) he
    apply hn
    simpa [Q,H,M] using hh
  have hdiv : (H*M)^k ∣ Q := by
    apply Finset.dvd_sum
    intro x _
    by_cases hx : g x = 0
    · simp [hx]
    · obtain ⟨hh,hm⟩ := hg x hx
      change k ≤ hits B o x at hh
      change k ≤ misses B o x at hm
      have split (p : ℝ[X]) (n : ℕ) (hp : k ≤ n) : p^k * p^(n-k) = p^n := by
        rw [← pow_add, show k+(n-k) = n by omega]
      refine ⟨C (g x) * H^(hits B o x-k) * M^(misses B o x-k), ?_⟩
      calc
        _ = C (g x) * ((H^k * H^(hits B o x-k)) * (M^k * M^(misses B o x-k))) := by
          rw [split _ _ hh, split _ _ hm]
        _ = _ := by rw [mul_pow]; ring
  have h₁ : H.natDegree = 1 := by dsimp [H]; compute_degree!
  have h₂ : M.natDegree = 1 := by dsimp [M]; compute_degree!
  have hnH : H ≠ 0 := by intro he; simp [he] at h₁
  have hnM : M ≠ 0 := by intro he; simp [he] at h₂
  have hh := (natDegree_le_of_dvd hdiv hnQ).trans hdeg
  simpa [natDegree_pow, natDegree_mul hnH hnM, h₁, h₂, Nat.mul_comm] using hh

/-- A pivotal-coordinate degree certificate. At a swing in `j`, suppose at
most `d-1` of the other marked coordinates agree with the orientation, and
at most `d-1` disagree. Then the arity bound improves from `2*d-1` to
`(3*d-1)/2`, counting the marked coordinates and `j`. -/
theorem pivot_degree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (j : ι) (B : Finset ι) (hj : j ∉ B) (o : Cube ι)
    (hn : fourierCoeff f {j} ≠ 0) (d : ℕ) (hd : fourierDegree f ≤ d)
    (hs : ∀ x, f x ≠ f (cutToggle j x) →
      (B.filter fun i => x i = o i).card < d ∧ (B.filter fun i => x i ≠ o i).card < d) :
    2*(B.card+1)+1 ≤ 3*d := by
  classical
  let g (x : Cube ι) := (f x - f (cutToggle j x)) * sign (x j)
  have raw (s : Finset ι) : fourierCoeff f s =
      (Fintype.card (Cube ι) : ℝ)⁻¹ * ∑ x, f x * character s x :=
    coeffAvg (inferInstance : Fintype (Cube ι)) f s
  have diff (t : Finset ι) (ht : j ∉ t) :
      (∑ x, g x * character t x) = 2 * ∑ x, f x * character (insert j t) x := by
    let F (x : Cube ι) := f x * character (insert j t) x
    have hp (x : Cube ι) : g x * character t x = F x + F (cutToggle j x) := by
      simp only [g,F,cut_toggle_char,Finset.mem_insert_self,ite_true,ch_ins ht]
      ring
    simp_rw [hp]
    rw [Finset.sum_add_distrib, (cutToggle j).sum_comp F]
    dsimp only [F]
    ring
  have cap (s : Finset ι) (h : fourierCoeff f s ≠ 0) : s.card ≤ d :=
    (Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)).trans hd
  have hdpos : 1 ≤ d := by simpa using cap {j} hn
  have mean : (∑ x, g x) ≠ 0 := by
    intro he
    have h : (∑ x, g x) = 2 * ∑ x, f x * character {j} x := by
      simpa [character] using diff ∅ (by simp)
    exact hn (by rw [raw, show (∑ x, f x * character {j} x) = 0 by linarith, mul_zero])
  have band (x : Cube ι) (hx : g x ≠ 0) :
      B.card+1-d ≤ hits B o x ∧ B.card+1-d ≤ misses B o x := by
    have hne : f x ≠ f (cutToggle j x) := by
      intro h; exact hx (by simp [g,h])
    have hh : hits B o x < d ∧ misses B o x < d := hs x hne
    have hc := counts B o x
    omega
  have top (t : Finset ι) (ht : t ⊆ B) (hc : d-1 < t.card) :
      (∑ x, g x * character t x) = 0 := by
    have hj' : j ∉ t := fun h => hj (ht h)
    have hz : fourierCoeff f (insert j t) = 0 := by
      by_contra he
      have hh := cap _ he
      rw [Finset.card_insert_of_notMem hj'] at hh
      omega
    rw [raw] at hz
    rw [diff t hj', (mul_eq_zero.mp hz).resolve_left (by positivity), mul_zero]
  have h := two_gaps g B o (B.card+1-d) (d-1) mean band top
  omega

private noncomputable def W {ι : Type*} (B : Finset ι) (x : Cube ι) : ℝ :=
  ∑ i ∈ B, sign (x i)

private noncomputable def radius {ι : Type*} [Fintype ι] (B : Finset ι) : ℝ :=
  average fun x => |W B x|

private theorem unit (b : Bool) : -1 ≤ sign b ∧ sign b ≤ 1 := by
  cases b <;> norm_num [sign]

private theorem odd_gap {ι : Type*} (B : Finset ι) (x : Cube ι) (ho : B.card % 2 = 1) :
    W B x ≤ -1 ∨ 1 ≤ W B x := by
  classical
  have grid (S : Finset ι) : ∃ k : ℤ, W S x = (S.card : ℝ) + 2*k := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp [W]⟩
    | @insert i S hi ih =>
      obtain ⟨k,hk⟩ := ih
      have he : W (insert i S) x = sign (x i) + W S x := Finset.sum_insert hi
      cases h : x i
      · exact ⟨k, by rw [he,hk,Finset.card_insert_of_notMem hi,h]; simp [sign]; ring⟩
      · exact ⟨k-1, by rw [he,hk,Finset.card_insert_of_notMem hi,h]; simp [sign]; ring⟩
  obtain ⟨k,hk⟩ := grid B
  rw [hk]
  have hh : (B.card : ℤ)+2*k ≤ -1 ∨ 1 ≤ (B.card : ℤ)+2*k := by omega
  exact_mod_cast hh

private theorem erase_walk {ι : Type*} [DecidableEq ι] (B : Finset ι)
    (i : ι) (hi : i ∈ B) (x : Cube ι) : W B x = W (B.erase i) x + sign (x i) :=
  (Finset.sum_erase_add B (fun j => sign (x j)) hi).symm

private theorem even_step {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Finset ι)
    (i : ι) (hi : i ∈ B) (ho : (B.erase i).card % 2 = 1) :
    radius B = radius (B.erase i) := by
  classical
  let e := cutToggle i
  have unchanged (x : Cube ι) : W (B.erase i) (e x) = W (B.erase i) x :=
    Finset.sum_congr rfl fun j hj => by
      simp [e,cutToggle,Ne.symm (Finset.mem_erase.mp hj).1]
  have negbit (x : Cube ι) : sign (e x i) = -sign (x i) := by
    cases h : x i <;> simp [e,cutToggle,h,sign]
  have pair (x : Cube ι) : |W B x| + |W B (e x)| = 2*|W (B.erase i) x| := by
    rw [erase_walk B i hi x, erase_walk B i hi (e x), unchanged, negbit]
    have hb := unit (x i)
    rcases odd_gap (B.erase i) x ho with h | h
    · rw [abs_of_nonpos (by linarith : W (B.erase i) x + sign (x i) ≤ 0),
        abs_of_nonpos (by linarith : W (B.erase i) x + -sign (x i) ≤ 0),
        abs_of_nonpos (by linarith : W (B.erase i) x ≤ 0)]
      ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ W (B.erase i) x + sign (x i)),
        abs_of_nonneg (by linarith : 0 ≤ W (B.erase i) x + -sign (x i)),
        abs_of_nonneg (by linarith : 0 ≤ W (B.erase i) x)]
      ring
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => pair x)
  rw [Finset.sum_add_distrib, e.sum_comp (fun x => |W B x|), ← Finset.mul_sum] at h
  unfold radius average
  congr 1
  linarith only [h]

private theorem odd_step {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Finset ι)
    (ho : B.card % 2 = 1) :
    (∑ i ∈ B, radius (B.erase i)) = ((B.card : ℝ)-1)*radius B := by
  classical
  have point (x : Cube ι) :
      (∑ i ∈ B, |W (B.erase i) x|) = ((B.card : ℝ)-1)*|W B x| := by
    have h (i : ι) (hi : i ∈ B) : W (B.erase i) x = W B x - sign (x i) := by
      linarith only [erase_walk B i hi x]
    rcases odd_gap B x ho with hn | hp
    · have he (i : ι) (hi : i ∈ B) : |W (B.erase i) x| = sign (x i) - W B x := by
        rw [h i hi, abs_of_nonpos (by linarith [(unit (x i)).1] : W B x - sign (x i) ≤ 0)]
        ring
      rw [Finset.sum_congr rfl he, Finset.sum_sub_distrib, abs_of_nonpos (by linarith)]
      simp only [Finset.sum_const,nsmul_eq_mul,← W]
      ring
    · have he (i : ι) (hi : i ∈ B) : |W (B.erase i) x| = W B x - sign (x i) := by
        rw [h i hi, abs_of_nonneg (by linarith [(unit (x i)).2] : 0 ≤ W B x - sign (x i))]
      rw [Finset.sum_congr rfl he, Finset.sum_sub_distrib, abs_of_nonneg (by linarith)]
      simp only [Finset.sum_const,nsmul_eq_mul,← W]
      ring
  unfold radius
  rw [← cut_avg_sum B (fun i x => |W (B.erase i) x|)]
  simp_rw [point]
  exact cut_avg_scale _ _

/-- Dimension bound for the mean absolute value of a simple random walk.
The extra `+1` accommodates the one-coordinate case and odd arities. -/
private theorem radius_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι) :
    3*(radius A)^2 ≤ 2*(A.card : ℝ)+1 := by
  classical
  suffices H : ∀ n : ℕ, ∀ B : Finset ι, B.card = n →
      3*(radius B)^2 ≤ 2*(n : ℝ)+1 ∧
        (0 < n → n % 2 = 0 → 3*(radius B)^2 ≤ 2*(n : ℝ)-1) from (H _ A rfl).1
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hB
    by_cases hz : n = 0
    · subst n
      simp [Finset.card_eq_zero.mp hB,radius,W,average]
    by_cases h₁ : n = 1
    · subst n
      obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hB
      have ab (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]
      have r : radius ({i} : Finset ι) = 1 := by
        have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by positivity
        simp [radius,W,ab,average,hc]
      norm_num [r]
    have nbig : 2 ≤ n := by omega
    have card (i : ι) (hi : i ∈ B) : (B.erase i).card = n-1 := by
      have := Finset.card_erase_add_one hi
      omega
    have hh (i : ι) (hi : i ∈ B) := ih (n-1) (by omega) (B.erase i) (card _ hi)
    have nr : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
    by_cases he : n%2 = 0
    · obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
      have hr := even_step B i hi (by rw [card i hi]; omega)
      have h := (hh i hi).1
      rw [← hr,nr] at h
      exact ⟨by linarith, fun _ _ => by linarith⟩
    · have ho : B.card % 2 = 1 := by omega
      have hpt (i : ι) (hi : i ∈ B) : 3*(radius (B.erase i))^2 ≤ 2*(n : ℝ)-3 := by
        have h := (hh i hi).2 (by omega) (by omega)
        rw [nr] at h; linarith
      have hs := Finset.sum_le_sum hpt
      simp only [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,hB] at hs
      have cs : ((∑ i ∈ B, radius (B.erase i))^2) ≤
          (B.card : ℝ) * ∑ i ∈ B, (radius (B.erase i))^2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) (fun i => radius (B.erase i))
      rw [odd_step B ho,hB] at cs
      have hp : 0 < (n : ℝ)-1 := by exact_mod_cast (show 1 < n by omega) |> sub_pos.mpr
      refine ⟨?_,fun _ hn => (he hn).elim⟩
      apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hp)).mp
      have hmul := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n : (0:ℝ) ≤ n)
      nlinarith only [cs,hmul]

/-- Sharp square-root estimate under a local swing-layer test at just one
contributing coordinate. All unmarked singleton coefficients must vanish. -/
theorem sharp_of_pivot_band {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (j : ι) (B : Finset ι) (hj : j ∉ B)
    (hn : fourierCoeff f {j} ≠ 0) (o : Cube ι)
    (hout : ∀ i, i ∉ insert j B → fourierCoeff f {i} = 0)
    (hs : ∀ x, f x ≠ f (cutToggle j x) →
      (B.filter fun i => x i = o i).card < fourierDegree f ∧
      (B.filter fun i => x i ≠ o i).card < fourierDegree f) :
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  classical
  let A := insert j B
  have hc : 2*A.card+1 ≤ 3*fourierDegree f := by
    simpa [A,Finset.card_insert_of_notMem hj] using
      pivot_degree f j B hj o hn _ le_rfl hs
  have hsum : singletonSum f = average (fun x => f x * W A x) := by
    calc
      _ = ∑ i ∈ A, fourierCoeff f {i} := (Finset.sum_subset (Finset.subset_univ A)
        (fun i _ hi => hout i hi)).symm
      _ = ∑ i ∈ A, average (fun x => f x * sign (x i)) := by
        simp only [coeffAvg (inferInstance : Fintype (Cube ι)),character,Finset.prod_singleton]
      _ = _ := by rw [← cut_avg_sum A (fun i x => f x * sign (x i))]; simp [W,Finset.mul_sum]
  have hle : singletonSum f ≤ radius A := by
    rw [hsum]
    unfold radius average
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro x _
    rcases hf x with h|h
    · simpa [h] using neg_le_abs (W A x)
    · simpa [h] using le_abs_self (W A x)
  have hr := radius_bound A
  have hc' : 2*(A.card : ℝ)+1 ≤ 3*(fourierDegree f : ℝ) := by exact_mod_cast hc
  by_contra! h
  have bad := mul_self_lt_mul_self (Real.sqrt_nonneg _) (h.trans_le hle)
  nlinarith only [bad,hr,hc',Real.sq_sqrt (Nat.cast_nonneg (fourierDegree f))]

end SwingBand
```
