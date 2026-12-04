```lean
namespace AntichainDegree

open Polynomial

noncomputable section

private def part {ι : Type*} (T : Finset ι) (x : Cube ι) (b : Bool) : Finset ι :=
  T.filter fun i => x i = b

private def OnFace {ι : Type*} (T : Finset ι) (u x : Cube ι) : Prop :=
  ∀ i, i ∉ T → x i = u i

private def kernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (D : ι → ℝ[X]) : ℝ[X] :=
  ∑ x, C (f x) * ∏ i, (1 + C (sign (x i)) * D i)

private theorem sumDeg {α : Type*} (s : Finset α) (p : α → ℝ[X]) (k : ℕ)
    (h : ∀ i ∈ s, (p i).natDegree ≤ k) :
    (∑ i ∈ s, p i).natDegree ≤ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

private theorem prodDeg {α : Type*} (s : Finset α) (p : α → ℝ[X])
    (h : ∀ i, (p i).natDegree ≤ 1) :
    (∏ i ∈ s, p i).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine Polynomial.natDegree_mul_le.trans ?_
    have := h i
    omega

private theorem kernelDegree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (D : ι → ℝ[X]) (hD : ∀ i, (D i).natDegree ≤ 1) :
    (kernel f D).natDegree ≤ fourierDegree f := by
  classical
  let U := (Finset.univ : Finset ι).powerset
  have expand (x : Cube ι) :
      (∏ i, (1 + C (sign (x i)) * D i)) =
        ∑ s ∈ U, C (character s x) * ∏ i ∈ s, D i := by
    rw [Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro s _
    simp [character, Finset.prod_mul_distrib]
  have eqn : kernel f D =
      ∑ s ∈ U, C (∑ x, f x * character s x) * ∏ i ∈ s, D i := by
    calc
      _ = ∑ x, ∑ s ∈ U, C (f x * character s x) * ∏ i ∈ s, D i := by
        simp only [kernel, expand, Finset.mul_sum, map_mul, mul_assoc]
      _ = ∑ s ∈ U, ∑ x, C (f x * character s x) * ∏ i ∈ s, D i :=
        Finset.sum_comm
      _ = _ := by simp only [map_sum, Finset.sum_mul]
  rw [eqn]
  apply sumDeg
  intro s _
  by_cases hz : (∑ x, f x * character s x) = 0
  · simp [hz]
  · have hc : fourierCoeff f s ≠ 0 := by
      rw [coeffAvg (inferInstance : Fintype (Cube ι)), average]
      exact mul_ne_zero (by positivity) hz
    have hs : s.card ≤ fourierDegree f :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    refine Polynomial.natDegree_mul_le.trans ?_
    simp only [Polynomial.natDegree_C, zero_add]
    exact (prodDeg s D hD).trans hs

private theorem bitsProd {ι : Type*} (T : Finset ι) (x : Cube ι) :
    (∏ i ∈ T, (1 + C (sign (x i)) * X : ℝ[X])) =
      (1-X)^(part T x true).card * (1+X)^(part T x false).card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [part]
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi, ih]
    cases hb : x i <;>
      simp [part, Finset.filter_insert, hi, hb, sign, pow_succ, sub_eq_add_neg,
        mul_assoc, mul_left_comm, mul_comm]

private theorem faceGap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (T : Finset ι) (u : Cube ι) (a b : ℕ)
    (hn : ∀ x, 0 ≤ f x) (hex : ∃ x, OnFace T u x ∧ f x ≠ 0)
    (hab : ∀ x, OnFace T u x → f x ≠ 0 →
      a ≤ (part T x true).card ∧ b ≤ (part T x false).card) :
    a + b ≤ fourierDegree f := by
  classical
  let D (i : ι) : ℝ[X] := if i ∈ T then X else C (sign (u i))
  let F (x : Cube ι) (i : ι) : ℝ[X] := 1 + C (sign (x i)) * D i
  have hit (x : Cube ι) (hx : OnFace T u x) :
      (∏ i, F x i) =
        ((1-X)^(part T x true).card * (1+X)^(part T x false).card) *
          (2 : ℝ[X])^Tᶜ.card := by
    rw [← Finset.prod_mul_prod_compl T (F x)]
    congr 1
    · rw [← bitsProd T x]
      exact Finset.prod_congr rfl fun i hi => by simp [F, D, hi]
    · calc
        _ = ∏ _i ∈ Tᶜ, (2 : ℝ[X]) := by
          apply Finset.prod_congr rfl
          intro i hi
          have hni := Finset.mem_compl.mp hi
          dsimp only [F]
          rw [hx i hni]
          cases h : u i <;> norm_num [D, hni, h, sign]
        _ = _ := by simp
  have miss (x : Cube ι) (hx : ¬ OnFace T u x) : (∏ i, F x i) = 0 := by
    unfold OnFace at hx
    push_neg at hx
    obtain ⟨i, hi, hne⟩ := hx
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases e : x i <;> cases v : u i <;> simp_all [F, D, sign]
  let E := Polynomial.evalRingHom (0 : ℝ)
  have he (x : Cube ι) : E (C (f x) * ∏ i, F x i) =
      if OnFace T u x then f x * (2 : ℝ)^Tᶜ.card else 0 := by
    by_cases h : OnFace T u x
    · rw [if_pos h, hit x h]
      simp [E]
    · simp [miss x h, h]
  have hne : kernel f D ≠ 0 := by
    have hp : 0 < E (kernel f D) := by
      change 0 < E (∑ x, C (f x) * ∏ i, F x i)
      rw [map_sum]
      simp_rw [he]
      apply Finset.sum_pos'
      · intro x _
        split_ifs
        · exact mul_nonneg (hn x) (by positivity)
        · exact le_rfl
      · obtain ⟨x, hx, hfx⟩ := hex
        exact ⟨x, Finset.mem_univ _, by
          rw [if_pos hx]
          exact mul_pos (lt_of_le_of_ne (hn x) (Ne.symm hfx)) (by positivity)⟩
    intro h
    simp [h] at hp
  have hdvd : ((1-X : ℝ[X])^a * (1+X)^b) ∣ kernel f D := by
    change _ ∣ ∑ x, C (f x) * ∏ i, F x i
    apply Finset.dvd_sum
    intro x _
    by_cases h : OnFace T u x
    · by_cases hf : f x = 0
      · simp [hf]
      · obtain ⟨h₁,h₂⟩ := hab x h hf
        obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h₁
        obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le h₂
        refine ⟨C (f x) * (1-X)^k * (1+X)^l * (2 : ℝ[X])^Tᶜ.card, ?_⟩
        rw [hit x h, hk, hl]
        simp only [pow_add]
        ring
    · simp [miss x h]
  have d₁ : (1-X : ℝ[X]).natDegree = 1 := by compute_degree <;> norm_num
  have d₂ : (1+X : ℝ[X]).natDegree = 1 := by compute_degree <;> norm_num
  have n₁ : (1-X : ℝ[X]) ≠ 0 := by intro h; simp [h] at d₁
  have n₂ : (1+X : ℝ[X]) ≠ 0 := by intro h; simp [h] at d₂
  have h := Polynomial.natDegree_le_of_dvd hdvd hne
  simp only [Polynomial.natDegree_mul (pow_ne_zero a n₁) (pow_ne_zero b n₂),
    Polynomial.natDegree_pow, d₁, d₂, Nat.mul_one] at h
  exact h.trans (kernelDegree f D fun i => by by_cases hi : i ∈ T <;> simp [D, hi])

private theorem partCards {ι : Type*} (T : Finset ι) (x : Cube ι) :
    (part T x true).card + (part T x false).card = T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [part]
  | @insert i T hi ih =>
    cases hb : x i <;> simp [part, Finset.filter_insert, hi, hb] at ih ⊢ <;> omega

theorem nonnegative_antichain_degree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hn : ∀ x, 0 ≤ f x) (hex : ∃ x, f x ≠ 0)
    (hanti : ∀ x y, f x ≠ 0 → f y ≠ 0 → (∀ i, x i = true → y i = true) → x = y) :
    2 * Fintype.card ι ≤ 3 * fourierDegree f := by
  classical
  have cap (u : Cube ι) (hu : f u ≠ 0) (b : Bool) :
      (part Finset.univ u b).card ≤ fourierDegree f := by
    let T := part Finset.univ u b
    have uniq (x : Cube ι) (hx : OnFace T u x) (hf : f x ≠ 0) : x = u := by
      cases b with
      | false =>
        apply (hanti u x hu hf ?_).symm
        intro i hi
        exact (hx i (by simp [T, part, hi])).trans hi
      | true =>
        apply hanti x u hf hu
        intro i hi
        by_cases hui : u i = true
        · exact hui
        · exact (hx i (by simp [T, part, hui])).symm.trans hi
    have H := faceGap f T u (part T u true).card (part T u false).card hn
      ⟨u, fun _ _ => rfl, hu⟩ (fun x hx hf => by rw [uniq x hx hf]; exact ⟨le_rfl, le_rfl⟩)
    have hT : part T u b = T := by ext i; simp [T, part]
    change T.card ≤ _
    cases b <;> rw [hT] at H <;> omega
  obtain ⟨u, hu⟩ := hex
  let k := Fintype.card ι - fourierDegree f
  have H := faceGap f Finset.univ u k k hn ⟨u, fun _ _ => rfl, hu⟩ (by
    intro x _ hx
    have h₁ := cap x hx true
    have h₂ := cap x hx false
    have hc := partCards Finset.univ x
    rw [Finset.card_univ] at hc
    dsimp [k]
    omega)
  dsimp [k] at H
  omega

private def consEquiv (n : ℕ) : Bool × Cube (Fin n) ≃ Cube (Fin (n+1)) where
  toFun z := Fin.cons z.1 z.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv := by intro z; cases z; rfl
  right_inv := by
    intro x
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> rfl

theorem sum_halves {n : ℕ} (g : Cube (Fin (n+1)) → ℝ) :
    (∑ x, g x) = (∑ x : Cube (Fin n), g (Fin.cons false x)) +
      ∑ x : Cube (Fin n), g (Fin.cons true x) := by
  calc
    _ = ∑ z : Bool × Cube (Fin n), g (Fin.cons z.1 z.2) := ((consEquiv n).sum_comp g).symm
    _ = _ := by simp [Fintype.sum_prod_type, add_comm]

def headDiff {n : ℕ} (f : Cube (Fin (n+1)) → ℝ) (x : Cube (Fin n)) : ℝ :=
  f (Fin.cons false x) - f (Fin.cons true x)

private theorem lift_card {n : ℕ} (f : Cube (Fin (n+1)) → ℝ) (s : Finset (Fin n))
    (hs : fourierCoeff (headDiff f) s ≠ 0) : s.card + 1 ≤ fourierDegree f := by
  classical
  let R := insert (0 : Fin (n+1)) (s.map (Fin.succEmb n))
  have h0 : (0 : Fin (n+1)) ∉ s.map (Fin.succEmb n) := by simp [Finset.mem_map]
  have chi (b : Bool) (x : Cube (Fin n)) :
      character R (Fin.cons b x) = sign b * character s x := by
    dsimp only [R]
    rw [ch_ins h0]
    simp [character, Finset.prod_map]
  have heq : (∑ x, f x * character R x) = ∑ x, headDiff f x * character s x := by
    rw [sum_halves (fun x => f x * character R x)]
    simp [chi, sign, headDiff, sub_eq_add_neg, add_mul, Finset.sum_add_distrib]
  have hc : fourierCoeff f R ≠ 0 := by
    rw [coeffAvg (inferInstance : Fintype (Cube (Fin (n+1)))), average, heq]
    rw [coeffAvg (inferInstance : Fintype (Cube (Fin n))), average] at hs
    exact mul_ne_zero (by positivity) (right_ne_zero_of_mul hs)
  have H : R.card ≤ fourierDegree f :=
    Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
  simpa [R, Finset.card_insert_of_notMem h0] using H

theorem pivotal_arity {n : ℕ} (f : Cube (Fin (n+1)) → ℝ)
    (hn : ∀ x, 0 ≤ headDiff f x) (hex : ∃ x, headDiff f x ≠ 0)
    (ha : ∀ x y, headDiff f x ≠ 0 → headDiff f y ≠ 0 →
      (∀ i, x i = true → y i = true) → x = y) :
    2*(n+1) + 1 ≤ 3 * fourierDegree f := by
  classical
  have H := nonnegative_antichain_degree (headDiff f) hn hex ha
  rw [Fintype.card_fin] at H
  have hc : fourierCoeff (headDiff f) ∅ ≠ 0 := by
    rw [coeffAvg (inferInstance : Fintype (Cube (Fin n))), average]
    apply mul_ne_zero (by positivity)
    simp only [character, Finset.prod_empty, mul_one]
    obtain ⟨x,hx⟩ := hex
    exact ne_of_gt (Finset.sum_pos' (fun y _ => hn y)
      ⟨x, Finset.mem_univ _, lt_of_le_of_ne (hn x) (Ne.symm hx)⟩)
  have one := lift_card f ∅ hc
  simp only [Finset.card_empty, zero_add] at one
  have hd : fourierDegree (headDiff f) ≤ fourierDegree f - 1 := by
    apply Finset.sup_le
    intro s hs
    have := lift_card f s (Finset.mem_filter.mp hs).2
    omega
  omega

def weightSum {n : ℕ} (w : Fin n → ℝ) (x : Cube (Fin n)) : ℝ :=
  ∑ i, if x i then w i else 0

def halfspace {n : ℕ} (a : ℝ) (w : Fin n → ℝ) (t : ℝ) (x : Cube (Fin (n+1))) : ℝ :=
  if weightSum w (fun i => x i.succ) + (if x 0 then a else 0) < t then 1 else -1

private theorem halfspace_head {n : ℕ} (a : ℝ) (w : Fin n → ℝ) (t : ℝ) (ha : 0 ≤ a)
    (x : Cube (Fin n)) :
    headDiff (halfspace a w t) x =
      if weightSum w x < t ∧ t ≤ weightSum w x + a then 2 else 0 := by
  change (if weightSum w x + 0 < t then (1:ℝ) else -1) -
    (if weightSum w x + a < t then 1 else -1) = _
  rw [add_zero]
  by_cases hl : weightSum w x < t
  · by_cases hr : weightSum w x + a < t
    · norm_num [hl, hr, not_le.mpr hr]
    · norm_num [hl, hr, le_of_not_gt hr]
  · have hr : ¬ weightSum w x + a < t := by linarith
    simp [hl, hr]

private theorem strict_weight_gap {n : ℕ} (a : ℝ) (w : Fin n → ℝ) (ha : 0 ≤ a)
    (hw : ∀ i, a ≤ w i) (x y : Cube (Fin n))
    (hxy : ∀ i, x i = true → y i = true) (hne : x ≠ y) :
    weightSum w x + a ≤ weightSum w y := by
  classical
  have ex : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i,hi⟩ := ex
  have hbits : x i = false ∧ y i = true := by
    have h := hxy i
    cases ex : x i <;> cases ey : y i <;> simp_all
  have pt (j : Fin n) : (if x j then w j else 0) + (if j = i then a else 0) ≤
      (if y j then w j else 0) := by
    by_cases hj : j = i
    · subst j
      simpa [hbits.1, hbits.2] using hw i
    · have h := hxy j
      have hw0 := ha.trans (hw j)
      cases ex : x j <;> cases ey : y j <;> simp_all
  simpa [weightSum, Finset.sum_add_distrib] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => pt j)

theorem threshold_arity {n : ℕ} (a : ℝ) (w : Fin n → ℝ) (t : ℝ)
    (ha : 0 ≤ a) (hw : ∀ i, a ≤ w i)
    (hpiv : ∃ x, weightSum w x < t ∧ t ≤ weightSum w x + a) :
    2*(n+1) + 1 ≤ 3 * fourierDegree (halfspace a w t) := by
  classical
  apply pivotal_arity
  · intro x
    rw [halfspace_head a w t ha]
    split <;> norm_num
  · obtain ⟨x,hx⟩ := hpiv
    exact ⟨x, by simp [halfspace_head a w t ha, hx]⟩
  · intro x y hx hy hxy
    by_contra hne
    have band (z : Cube (Fin n)) (hz : headDiff (halfspace a w t) z ≠ 0) :
        weightSum w z < t ∧ t ≤ weightSum w z + a := by
      by_contra h
      exact hz (by simp [halfspace_head a w t ha, h])
    exact (not_lt_of_ge ((band x hx).2.trans (strict_weight_gap a w ha hw x y hxy hne)))
      (band y hy).1

private def rz {n : ℕ} (x : Cube (Fin n)) : ℝ := ∑ i, sign (x i)

private def M (n : ℕ) : ℝ := average (fun x : Cube (Fin n) => |rz x|)

private theorem rz_cons {n : ℕ} (b : Bool) (x : Cube (Fin n)) :
    rz (Fin.cons b x) = sign b + rz x := by
  simp [rz, Fin.sum_univ_succ]

private theorem oddGap {k : ℕ} (x : Cube (Fin (2*k+1))) :
    rz x ≤ -1 ∨ 1 ≤ rz x := by
  let v (i : Fin (2*k+1)) : ℤ := if x i then 1 else 0
  have pt (i) : sign (x i) = 1 - 2*(v i : ℝ) := by
    cases h : x i <;> norm_num [v, h, sign]
  have he : rz x = ((2*(k:ℤ)+1-2*∑ i, v i : ℤ) : ℝ) := by
    simp [rz, pt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hi : 2*(k:ℤ)+1-2*∑ i, v i ≤ -1 ∨ 1 ≤ 2*(k:ℤ)+1-2*∑ i, v i := by omega
  rw [he]
  rcases hi with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

private theorem avgHalves {n : ℕ} (g : Cube (Fin (n+1)) → ℝ) :
    2*average g = average (fun x => g (Fin.cons false x)) +
      average (fun x => g (Fin.cons true x)) := by
  have hc : (Fintype.card (Cube (Fin (n+1))) : ℝ) = 2*(Fintype.card (Cube (Fin n)):ℝ) := by
    simp [Cube, pow_succ, mul_comm]
  unfold average
  rw [sum_halves g, hc]
  have h : (Fintype.card (Cube (Fin n)):ℝ) ≠ 0 := by positivity
  field_simp [h] <;> ring

private theorem avgAdd {α : Type*} [Fintype α] (u v : α → ℝ) :
    average (fun x => u x + v x) = average u + average v := by
  simp only [average, Finset.sum_add_distrib, mul_add]

private theorem evenStep (k : ℕ) : M (2*k+1+1) = M (2*k+1) := by
  have he (x : Cube (Fin (2*k+1))) :
      |rz (Fin.cons false x)| + |rz (Fin.cons true x)| = 2*|rz x| := by
    rw [rz_cons, rz_cons]
    change |1 + rz x| + |-1 + rz x| = 2*|rz x|
    rcases oddGap x with hx | hx
    · rw [abs_of_nonpos (by linarith : 1+rz x ≤ 0),
        abs_of_nonpos (by linarith : -1+rz x ≤ 0), abs_of_nonpos (by linarith : rz x ≤ 0)]
      ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ 1+rz x),
        abs_of_nonneg (by linarith : 0 ≤ -1+rz x), abs_of_nonneg (by linarith : 0 ≤ rz x)]
      ring
  have h := avgHalves (n := 2*k+1) (fun x => |rz x|)
  rw [← avgAdd] at h
  simp only [he, cut_avg_scale] at h
  change 2*M _ = 2*M _ at h
  linarith only [h]

private def permCube {n : ℕ} (e : Fin n ≃ Fin n) : Cube (Fin n) ≃ Cube (Fin n) where
  toFun x j := x (e j)
  invFun x j := x (e.symm j)
  left_inv x := by funext j; simp
  right_inv x := by funext j; simp

private theorem rz_perm {n : ℕ} (e : Fin n ≃ Fin n) (x : Cube (Fin n)) :
    rz (permCube e x) = rz x := e.sum_comp (fun j => sign (x j))

private theorem omitMean {n : ℕ} (i : Fin (n+1)) :
    average (fun x => |rz x - sign (x i)|) = M n := by
  let e := Equiv.swap (0 : Fin (n+1)) i
  let G (x : Cube (Fin (n+1))) := |rz x - sign (x 0)|
  have hx (x : Cube (Fin (n+1))) : |rz x - sign (x i)| = G (permCube e x) := by
    dsimp only [G]
    rw [rz_perm]
    simp [permCube, e]
  have h₁ : average (fun x => |rz x - sign (x i)|) = average G := by
    simp only [average, hx, (permCube e).sum_comp G]
  have hG (b : Bool) (x : Cube (Fin n)) : G (Fin.cons b x) = |rz x| := by
    simp [G, rz_cons]
  have h₂ := avgHalves G
  simp only [hG] at h₂
  change 2*average G = M n + M n at h₂
  linarith only [h₁, h₂]

private theorem oddStep (k : ℕ) :
    (2*(k:ℝ)+1)*M (2*k) = (2*(k:ℝ))*M (2*k+1) := by
  have pt (x : Cube (Fin (2*k+1))) :
      (∑ i, |rz x - sign (x i)|) = (2*(k:ℝ))*|rz x| := by
    have hb (i) : -1 ≤ sign (x i) ∧ sign (x i) ≤ 1 := by
      cases h : x i <;> norm_num [sign]
    rcases oddGap x with hx | hx
    · have hi (i) := abs_of_nonpos (show rz x - sign (x i) ≤ 0 by linarith [(hb i).1])
      simp only [hi, Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change -(((2*k+1 : ℕ):ℝ)*rz x - rz x) = (2*(k:ℝ))*|rz x|
      rw [abs_of_nonpos (by linarith : rz x ≤ 0)]
      push_cast
      ring
    · have hi (i) := abs_of_nonneg (show 0 ≤ rz x - sign (x i) by linarith [(hb i).2])
      simp only [hi, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      change ((2*k+1 : ℕ):ℝ)*rz x - rz x = (2*(k:ℝ))*|rz x|
      rw [abs_of_nonneg (by linarith : 0 ≤ rz x)]
      push_cast
      ring
  have h := congrArg average (funext pt)
  rw [cut_avg_sum, cut_avg_scale] at h
  simpa only [omitMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, M] using h

private theorem Mbound (n : ℕ) : 3*(M n)^2 ≤ 2*(n:ℝ)+1 := by
  have hs (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]
  have h1 : M 1 = 1 := by simp [M, rz, Fin.sum_univ_one, hs, average]
  have od (k : ℕ) : 3*(M (2*k+1))^2 ≤ 4*(k:ℝ)+3 := by
    induction k with
    | zero => norm_num [h1]
    | succ k ih =>
      have he := oddStep (k+1)
      have ev : M (2*(k+1)) = M (2*k+1) := by
        rw [show 2*(k+1) = 2*k+1+1 by omega, evenStep]
      rw [ev] at he
      push_cast at he ⊢
      have he' : (2*(k:ℝ)+2)*M (2*(k+1)+1) = (2*(k:ℝ)+3)*M (2*k+1) := by
        linarith only [he]
      have hsq : ((2*(k:ℝ)+2)*M (2*(k+1)+1))^2 =
          ((2*(k:ℝ)+3)*M (2*k+1))^2 := congrArg (fun z : ℝ => z^2) he'
      have hh := mul_le_mul_of_nonneg_left ih (sq_nonneg (2*(k:ℝ)+3))
      apply (mul_le_mul_iff_of_pos_left (show 0 < (2*(k:ℝ)+2)^2 by positivity)).mp
      nlinarith only [hsq, hh]
  cases n with
  | zero => simp [M, rz, average]
  | succ n =>
    by_cases h : n%2 = 0
    · have he : n+1 = 2*(n/2)+1 := by omega
      rw [he]
      push_cast
      linarith only [od (n/2)]
    · have he : n+1 = 2*(n/2)+1+1 := by omega
      rw [he, evenStep]
      push_cast
      linarith only [od (n/2)]

theorem square_root_of_arity {n : ℕ} (f : Cube (Fin n) → ℝ) (hb : IsBoolean f)
    (hc : 2*n+1 ≤ 3*fourierDegree f) :
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  classical
  have hL : singletonSum f = average (fun x => f x * rz x) := by
    simp only [singletonSum, coeffAvg (inferInstance : Fintype (Cube (Fin n))),
      rz, character, Finset.prod_singleton, Finset.mul_sum, cut_avg_sum]
  have hm : singletonSum f ≤ M n := by
    rw [hL]
    unfold M average
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro x _
    rcases hb x with he | he
    · simpa [he] using neg_le_abs (rz x)
    · simpa [he] using le_abs_self (rz x)
  have hc' : 2*(n:ℝ)+1 ≤ 3*(fourierDegree f:ℝ) := by exact_mod_cast hc
  have hd : (M n)^2 ≤ (fourierDegree f:ℝ) := by linarith only [Mbound n, hc']
  calc
    singletonSum f ≤ |M n| := hm.trans (le_abs_self _)
    _ = Real.sqrt ((M n)^2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt hd

theorem threshold_singleton_bound {n : ℕ} (a : ℝ) (w : Fin n → ℝ) (t : ℝ)
    (ha : 0 ≤ a) (hw : ∀ i, a ≤ w i)
    (hpiv : ∃ x, weightSum w x < t ∧ t ≤ weightSum w x + a) :
    singletonSum (halfspace a w t) ≤ Real.sqrt (fourierDegree (halfspace a w t)) := by
  apply square_root_of_arity _ _ (threshold_arity a w t ha hw hpiv)
  intro x
  by_cases h : weightSum w (fun i => x i.succ) + (if x 0 then a else 0) < t
  · exact Or.inr (if_pos h)
  · exact Or.inl (if_neg h)

end

end AntichainDegree
```
