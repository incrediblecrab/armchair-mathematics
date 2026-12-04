```lean
namespace ParityRouting

-- Route the input to g rather than f exactly when the two fresh signs
-- agree with each other and disagree with the pivot sign.
noncomputable def route {ι : Type*} (f g : Cube ι → ℝ) (i u v : ι)
    (x : Cube ι) : ℝ :=
  f x + ((1 + sign (x u) * sign (x v) - sign (x u) * sign (x i) -
    sign (x v) * sign (x i)) / 4) * (g x - f x)

private def tog {ι : Type*} [DecidableEq ι] (j : ι) (S : Finset ι) : Finset ι :=
  if j ∈ S then S.erase j else insert j S

private theorem tog_char {ι : Type*} [DecidableEq ι] (j : ι) (S : Finset ι)
    (x : Cube ι) : sign (x j) * character S x = character (tog j S) x := by
  by_cases hj : j ∈ S
  · rw [tog, if_pos hj, ch_split hj x, ← mul_assoc, pack_sign_sq, one_mul]
  · rw [tog, if_neg hj, ch_ins hj x]

private theorem tog_size {ι : Type*} [DecidableEq ι] (j : ι) (S : Finset ι) :
    S.card ≤ (tog j S).card + 1 := by
  by_cases hj : j ∈ S
  · rw [tog, if_pos hj, Finset.card_erase_add_one hj]
  · rw [tog, if_neg hj]
    exact (Finset.card_le_card (Finset.subset_insert j S)).trans (Nat.le_succ _)

private theorem route_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Cube ι → ℝ) (i u v : ι) (S : Finset ι) :
    let δ := fun R : Finset ι => fourierCoeff g R - fourierCoeff f R
    4 * fourierCoeff (route f g i u v) S =
      4 * fourierCoeff f S + δ S + δ (tog v (tog u S)) -
        δ (tog i (tog u S)) - δ (tog i (tog v S)) := by
  let K (R : Finset ι) (x : Cube ι) :=
    g x * character R x - f x * character R x
  have hp (x : Cube ι) :
      4 * (route f g i u v x * character S x) =
        4 * (f x * character S x) + K S x + K (tog v (tog u S)) x -
          K (tog i (tog u S)) x - K (tog i (tog v S)) x := by
    simp only [route, K, ← tog_char]
    ring
  have H := Finset.sum_congr (s₁ := (Finset.univ : Finset (Cube ι))) rfl
    (fun x _ => hp x)
  simp only [K, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at H
  dsimp only
  simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average]
  linear_combination (Fintype.card (Cube ι) : ℝ)⁻¹ * H

private theorem fresh_pair {ι : Type*} [DecidableEq ι] (δ : Finset ι → ℝ)
    {j k : ι} (hjk : j ≠ k) (hz : ∀ S, j ∈ S → δ S = 0) (a : ι) :
    δ (tog k (tog j {a})) = if a = j then δ {k} else 0 := by
  by_cases ha : a = j
  · subst a
    simp [tog]
  · rw [if_neg ha]
    apply hz
    have hj : j ∈ tog j ({a} : Finset ι) := by simp [tog, Ne.symm ha]
    by_cases hk : k ∈ tog j ({a} : Finset ι)
    · rw [tog, if_pos hk]
      exact Finset.mem_erase.mpr ⟨hjk, hj⟩
    · rw [tog, if_neg hk]
      exact Finset.mem_insert_of_mem hj

-- A mask can be found by linear algebra over F₂: it must meet every
-- supported set in the top two levels evenly. Routing gains singleton
-- mass whenever the pivot carries more than half the mask's signed mass.
theorem degree_preserving_gain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (m : Cube ι) (i u v : ι) (d : ℕ)
    (hiu : i ≠ u) (hiv : i ≠ v) (huv : u ≠ v) (hmi : m i = true)
    (hf : IsBoolean f) (hmean : average f = 0) (hd : fourierDegree f ≤ d)
    (fresh : ∀ S : Finset ι, u ∈ S ∨ v ∈ S → fourierCoeff f S = 0)
    (room : ∀ S : Finset ι, fourierCoeff f S ≠ 0 → character S m ≠ 1 →
      S.card + 2 ≤ d) :
    ∃ F : Cube ι → ℝ, IsBoolean F ∧ average F = 0 ∧ fourierDegree F ≤ d ∧
      singletonSum F = singletonSum f + fourierCoeff f {i} -
        (∑ a : ι, if m a then fourierCoeff f {a} else 0) / 2 := by
  let g (x : Cube ι) := f (delayReflect m x)
  let F := route f g i u v
  let δ (S : Finset ι) := fourierCoeff g S - fourierCoeff f S
  have df (S : Finset ι) :
      δ S = (character S m - 1) * fourierCoeff f S := by
    change fourierCoeff g S - fourierCoeff f S = _
    rw [show fourierCoeff g S = character S m * fourierCoeff f S from
      (delay_reflect_laws f m).2 S]
    ring
  have du (S : Finset ι) (hs : u ∈ S) : δ S = 0 := by
    rw [df, fresh S (Or.inl hs), mul_zero]
  have dv (S : Finset ι) (hs : v ∈ S) : δ S = 0 := by
    rw [df, fresh S (Or.inr hs), mul_zero]
  have budget (S : Finset ι) (hs : δ S ≠ 0) : S.card + 2 ≤ d := by
    apply room S
    · intro he
      exact hs (by rw [df, he, mul_zero])
    · intro he
      exact hs (by rw [df, he, sub_self, zero_mul])
  have form (S : Finset ι) :
      4 * fourierCoeff F S = 4 * fourierCoeff f S + δ S +
        δ (tog v (tog u S)) - δ (tog i (tog u S)) - δ (tog i (tog v S)) :=
    route_coeff f g i u v S
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro x
    have wt (a b c : Bool) :
        (1 + sign b * sign c - sign b * sign a - sign c * sign a) / 4 = 0 ∨
        (1 + sign b * sign c - sign b * sign a - sign c * sign a) / 4 = 1 := by
      cases a <;> cases b <;> cases c <;> norm_num [sign]
    rcases wt (x i) (x u) (x v) with h | h
    · have he : F x = f x := by simp only [F, route, h, zero_mul, add_zero]
      rw [he]
      exact hf x
    · have he : F x = g x := by
        dsimp only [F, route]
        rw [h]
        ring
      rw [he]
      exact hf (delayReflect m x)
  · have de : δ ∅ = 0 := by simp [df, character]
    have pair0 (j k : ι) (hjk : j ≠ k) (hz : ∀ S, j ∈ S → δ S = 0) :
        δ (tog k (tog j ∅)) = 0 := by
      apply hz
      simp [tog, hjk, Ne.symm hjk]
    have H := form ∅
    rw [de, pair0 u v huv du, pair0 u i (Ne.symm hiu) du,
      pair0 v i (Ne.symm hiv) dv] at H
    have emp (b : Cube ι → ℝ) : fourierCoeff b ∅ = average b := by
      rw [coeffAvg (inferInstance : Fintype (Cube ι))]
      simp [character]
    rw [emp F, emp f, hmean] at H
    linarith only [H]
  · apply Finset.sup_le
    intro S hm
    by_contra! hbig
    have hn := (Finset.mem_filter.mp hm).2
    have hc : fourierCoeff f S = 0 := by
      by_contra h
      have hh : S.card ≤ fourierDegree f :=
        Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    have zero_at (R : Finset ι) (hR : S.card ≤ R.card + 2) : δ R = 0 := by
      by_contra h
      have := budget R h
      omega
    have two (j k : ι) : S.card ≤ (tog k (tog j S)).card + 2 := by
      have h₁ := tog_size j S
      have h₂ := tog_size k (tog j S)
      omega
    have H := form S
    rw [hc, zero_at S (by omega), zero_at _ (two u v), zero_at _ (two u i),
      zero_at _ (two v i)] at H
    exact hn (by linarith only [H])
  · have one (a : ι) :
        4 * fourierCoeff F {a} = 4 * fourierCoeff f {a} + δ {a} -
          (if a = u then δ {i} else 0) - (if a = v then δ {i} else 0) := by
      have H := form {a}
      rw [fresh_pair δ huv du, fresh_pair δ (Ne.symm hiu) du,
        fresh_pair δ (Ne.symm hiv) dv, dv {v} (by simp)] at H
      simpa using H
    have sing (a : ι) :
        δ {a} = -2 * (if m a then fourierCoeff f {a} else 0) := by
      rw [df]
      cases ha : m a <;> simp [character, sign, ha] <;> ring
    have ds : (∑ a : ι, δ {a}) =
        -2 * ∑ a : ι, if m a then fourierCoeff f {a} else 0 := by
      simp only [sing, Finset.mul_sum]
    have di : δ {i} = -2 * fourierCoeff f {i} := by simpa [hmi] using sing i
    have su : (∑ a : ι, if a = u then δ {i} else 0) = δ {i} := by simp
    have sv : (∑ a : ι, if a = v then δ {i} else 0) = δ {i} := by simp
    have H := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl
      (fun a _ => one a)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ds, su, sv, di] at H
    unfold singletonSum
    linarith only [H]

end ParityRouting
```
