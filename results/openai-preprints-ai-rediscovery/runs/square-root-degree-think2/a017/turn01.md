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
    exact (Polynomial.natDegree_mul_le _ _).trans (by have := h i; omega)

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
    exact (Polynomial.natDegree_mul_le _ _).trans (by
      simpa using (prodDeg s D hD).trans hs)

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

/-- On a face meeting the positive support, the numbers of empty layers at
the two ends of the face add up to at most the Fourier degree. -/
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
    simpa [h] using hp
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
    Polynomial.natDegree_pow, d₁, d₂, Nat.mul_one, Nat.one_mul] at h
  exact h.trans (kernelDegree f D fun i => by by_cases hi : i ∈ T <;> simp [D, hi])

private theorem partCards {ι : Type*} (T : Finset ι) (x : Cube ι) :
    (part T x true).card + (part T x false).card = T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [part]
  | @insert i T hi ih =>
    cases hb : x i <;> simp [part, Finset.filter_insert, hi, hb] at ih ⊢ <;> omega

/-- A nonzero nonnegative function supported on an antichain has degree at
least `2n/3`. In particular this applies to the pivotal indicator of a
weakest relevant input of a monotone linear threshold gate. -/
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

end

end AntichainDegree
```
