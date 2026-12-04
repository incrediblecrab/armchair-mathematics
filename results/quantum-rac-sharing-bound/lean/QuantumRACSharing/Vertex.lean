import QuantumRACSharing.Reduction

/-!
# Sign averages and the vertex bound (layer L2)

`signExp φ k = E φ(S_k)` for a sum `S_k` of `k` independent uniform signs, `vertexExp φ k θ =
E φ(S_k + θ s)`, and `signMean φ a = E_x φ(Σ_j s_j a_j)`. For convex `φ` and `|a_j| ≤ 1` with
`ℓ = Σ_j |a_j|`, the sign average is largest at the vertex `(1, …, 1, ℓ − ⌊ℓ⌋, 0, …, 0)`:
`signMean φ a ≤ vertexExp φ ⌊ℓ⌋ (ℓ − ⌊ℓ⌋)`. The proof is by induction on `n`, merging two
fractional coordinates at a time (a convex function of one variable on an interval is largest at an
endpoint).
-/

namespace QuantumRAC

open scoped BigOperators


noncomputable def signExp : (ℝ → ℝ) → ℕ → ℝ
  | φ, 0 => φ 0
  | φ, k + 1 => (signExp (fun z => φ (z + 1)) k + signExp (fun z => φ (z - 1)) k) / 2

noncomputable def vertexExp (φ : ℝ → ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  (signExp (fun z => φ (z + θ)) k + signExp (fun z => φ (z - θ)) k) / 2

noncomputable def signMean {n : ℕ} (φ : ℝ → ℝ) (a : Fin n → ℝ) : ℝ :=
  (1 / 2 ^ n) * ∑ x : Fin n → Fin 2, φ (∑ j, sgn (x j) * a j)

lemma signMean_zero (φ : ℝ → ℝ) (a : Fin 0 → ℝ) : signMean φ a = φ 0 := by
  classical
  simp [signMean, Fintype.card_fun]

lemma signMean_cons {n : ℕ} (φ : ℝ → ℝ) (a₀ : ℝ) (a : Fin n → ℝ) :
    signMean φ (Fin.cons a₀ a : Fin (n + 1) → ℝ) =
      (signMean (fun z => φ (z + a₀)) a + signMean (fun z => φ (z - a₀)) a) / 2 := by
  classical
  let e : (Fin 2 × (Fin n → Fin 2)) ≃ (Fin (n + 1) → Fin 2) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun x => (x 0, fun j => x j.succ)
      left_inv := by
        rintro ⟨c, x⟩
        simp
      right_inv := by
        intro x
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp }
  let F : (Fin (n + 1) → Fin 2) → ℝ := fun x =>
    φ (∑ j, sgn (x j) * (Fin.cons a₀ a : Fin (n + 1) → ℝ) j)
  have he : (∑ x, F x) = ∑ p : Fin 2 × (Fin n → Fin 2), F (e p) :=
    (e.sum_comp F).symm
  have ev (c : Fin 2) (x : Fin n → Fin 2) :
      F (e (c, x)) = φ ((∑ j, sgn (x j) * a j) + sgn c * a₀) := by
    change φ (∑ j, sgn ((Fin.cons c x : Fin (n + 1) → Fin 2) j) *
      (Fin.cons a₀ a : Fin (n + 1) → ℝ) j) = _
    rw [Fin.sum_univ_succ]
    simp [add_comm]
  have h₀ : sgn 0 = 1 := by simp [sgn]
  have h₁ : sgn 1 = -1 := by simp [sgn, show (1 : Fin 2) ≠ 0 by decide]
  have hn : (2 : ℝ) ^ n ≠ 0 := by positivity
  unfold signMean
  rw [he, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [ev, h₀, h₁, one_mul, neg_one_mul, sub_eq_add_neg, pow_succ]
  field_simp [hn] <;> ring

lemma signExp_mono {φ ψ : ℝ → ℝ} (h : ∀ z, φ z ≤ ψ z) (k : ℕ) : signExp φ k ≤ signExp ψ k := by
  induction k generalizing φ ψ with
  | zero => simpa only [signExp] using h 0
  | succ k ih =>
    simp only [signExp]
    apply div_le_div_of_nonneg_right
    · apply add_le_add
      · apply ih
        intro z
        exact h (z + 1)
      · apply ih
        intro z
        exact h (z - 1)
    · norm_num

lemma signExp_affine (φ ψ : ℝ → ℝ) (α β : ℝ) (k : ℕ) :
    signExp (fun z => α * φ z + β * ψ z) k = α * signExp φ k + β * signExp ψ k := by
  induction k generalizing φ ψ with
  | zero => simp only [signExp]
  | succ k ih =>
    simp only [signExp]
    rw [ih (fun z => φ (z + 1)) (fun z => ψ (z + 1)),
        ih (fun z => φ (z - 1)) (fun z => ψ (z - 1))]
    ring

private lemma rac_convex_shift {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (t : ℝ) :
    ConvexOn ℝ Set.univ (fun z => φ (z + t)) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have H := hφ.2 (Set.mem_univ (x + t)) (Set.mem_univ (y + t)) ha hb hab
  simp only [smul_eq_mul] at H ⊢
  have he : a * x + b * y + t = a * (x + t) + b * (y + t) := by
    calc
      _ = a * x + b * y + (a + b) * t := by rw [hab, one_mul]
      _ = _ := by ring
  rw [he]
  exact H

lemma convexOn_signExp_shift {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (k : ℕ) :
    ConvexOn ℝ Set.univ (fun h => signExp (fun z => φ (z + h)) k) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  calc
    signExp (fun z => φ (z + (a * x + b * y))) k ≤
        signExp (fun z => a * φ (z + x) + b * φ (z + y)) k := by
      apply signExp_mono
      intro z
      simpa only [smul_eq_mul, add_comm] using
        ((rac_convex_shift hφ z).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab)
    _ = _ := signExp_affine (fun z => φ (z + x)) (fun z => φ (z + y)) a b k

lemma vertexExp_zero (φ : ℝ → ℝ) (k : ℕ) : vertexExp φ k 0 = signExp φ k := by
  simp [vertexExp] <;> ring

lemma vertexExp_one (φ : ℝ → ℝ) (k : ℕ) : vertexExp φ k 1 = signExp φ (k + 1) := by
  simp only [vertexExp, signExp]

private lemma rac_pair_le {F : ℝ → ℝ} (hF : ConvexOn ℝ Set.univ F)
    {d t : ℝ} (hlo : -t ≤ d) (hhi : d ≤ t) :
    F d + F (-d) ≤ F t + F (-t) := by
  by_cases ht : t = 0
  · have hd : d = 0 := by linarith
    simp [hd, ht]
  · let u : ℝ := (t + d) / (2 * t)
    let v : ℝ := (t - d) / (2 * t)
    have hu : 0 ≤ u := div_nonneg (by linarith) (by linarith)
    have hv : 0 ≤ v := div_nonneg (by linarith) (by linarith)
    have huv : u + v = 1 := by
      dsimp only [u, v]
      field_simp [ht] <;> ring
    have hp : u * t + v * (-t) = d := by
      dsimp only [u, v]
      field_simp [ht] <;> ring
    have hm : u * (-t) + v * t = -d := by
      calc
        _ = -(u * t + v * (-t)) := by ring
        _ = -d := by rw [hp]
    have H₁ := hF.2 (Set.mem_univ t) (Set.mem_univ (-t)) hu hv huv
    have H₂ := hF.2 (Set.mem_univ (-t)) (Set.mem_univ t) hu hv huv
    simp only [smul_eq_mul, hp, hm] at H₁ H₂
    calc
      F d + F (-d) ≤ (u * F t + v * F (-t)) + (u * F (-t) + v * F t) :=
        add_le_add H₁ H₂
      _ = (u + v) * (F t + F (-t)) := by ring
      _ = _ := by rw [huv, one_mul]

private lemma rac_floor_eq {x : ℝ} {m : ℕ} (hlo : (m : ℝ) ≤ x)
    (hhi : x < (m : ℝ) + 1) : ⌊x⌋₊ = m := by
  have hx : 0 ≤ x := (Nat.cast_nonneg m).trans hlo
  apply (Nat.floor_eq_iff hx).2
  exact ⟨hlo, by simpa using hhi⟩

lemma merge_two {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (k : ℕ) {α θ : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (vertexExp (fun z => φ (z + α)) k θ + vertexExp (fun z => φ (z - α)) k θ) / 2 ≤
      vertexExp φ (k + ⌊α + θ⌋₊) (α + θ - ⌊α + θ⌋₊) := by
  let F : ℝ → ℝ := fun t => signExp (fun z => φ (z + t)) k
  have hF : ConvexOn ℝ Set.univ F := convexOn_signExp_shift hφ k
  have expand (u v : ℝ) :
      vertexExp (fun z => φ (z + u)) k v = (F (v + u) + F (-v + u)) / 2 := by
    simp only [vertexExp, F, sub_eq_add_neg, add_assoc]
  have hL :
      (vertexExp (fun z => φ (z + α)) k θ + vertexExp (fun z => φ (z - α)) k θ) / 2 =
        (F (α + θ) + F (-(α + θ)) + (F (α - θ) + F (-(α - θ)))) / 4 := by
    simp only [sub_eq_add_neg, expand]
    rw [show θ + α = α + θ by ring,
        show -θ + α = α + -θ by ring,
        show θ + -α = -(α + -θ) by ring,
        show -θ + -α = -(α + θ) by ring]
    ring
  rw [hL]
  by_cases h : α + θ < 1
  · have hf : ⌊α + θ⌋₊ = 0 := by
      apply rac_floor_eq <;> norm_num <;> linarith
    have hV (t : ℝ) : vertexExp φ k t = (F t + F (-t)) / 2 := by
      simp only [vertexExp, F, sub_eq_add_neg]
    rw [hf]
    simp only [Nat.add_zero, Nat.cast_zero, sub_zero, hV]
    have H := rac_pair_le hF (d := α - θ) (t := α + θ) (by linarith) (by linarith)
    linarith only [H]
  · have hf : ⌊α + θ⌋₊ = 1 := by
      apply rac_floor_eq <;> norm_num <;> linarith
    have step (r : ℝ) :
        vertexExp φ (k + 1) r =
          ((F (1 + r) + F (-1 + r)) / 2 + (F (1 - r) + F (-1 - r)) / 2) / 2 := by
      simp only [vertexExp, signExp, F, sub_eq_add_neg, add_assoc]
    have hV (s : ℝ) : vertexExp φ (k + 1) (s - 1) =
        (F s + F (-s) + (F (2 - s) + F (-(2 - s)))) / 4 := by
      rw [step, show 1 + (s - 1) = s by ring,
          show -1 + (s - 1) = -(2 - s) by ring,
          show 1 - (s - 1) = 2 - s by ring,
          show -1 - (s - 1) = -s by ring]
      ring
    rw [hf]
    simp only [Nat.cast_one, hV]
    have H := rac_pair_le hF (d := α - θ) (t := 2 - (α + θ)) (by linarith) (by linarith)
    linarith only [H]

theorem signMean_le_vertexExp {n : ℕ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (a : Fin n → ℝ)
    (ha : ∀ j, |a j| ≤ 1) :
    signMean φ a ≤ vertexExp φ ⌊∑ j, |a j|⌋₊ (∑ j, |a j| - ⌊∑ j, |a j|⌋₊) := by
  classical
  induction n generalizing φ with
  | zero =>
    rw [signMean_zero]
    simp [vertexExp, signExp] <;> linarith
  | succ n ih =>
    let b : Fin n → ℝ := fun j => a j.succ
    let u : ℝ := |a 0|
    let l : ℝ := ∑ j, |b j|
    let k : ℕ := ⌊l⌋₊
    let t : ℝ := l - (k : ℝ)
    have hcons : (Fin.cons (a 0) b : Fin (n + 1) → ℝ) = a := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [b]
    have hs : signMean φ a =
        (signMean (fun z => φ (z + a 0)) b + signMean (fun z => φ (z - a 0)) b) / 2 := by
      calc
        signMean φ a = signMean φ (Fin.cons (a 0) b) := congrArg (signMean φ) hcons.symm
        _ = _ := signMean_cons φ (a 0) b
    have hs' : signMean φ a =
        (signMean (fun z => φ (z + u)) b + signMean (fun z => φ (z - u)) b) / 2 := by
      rw [hs]
      by_cases h₀ : 0 ≤ a 0
      · simp only [u, abs_of_nonneg h₀]
      · simp only [u, abs_of_nonpos (le_of_not_ge h₀), sub_eq_add_neg, neg_neg] <;> ring
    have hb (j : Fin n) : |b j| ≤ 1 := ha j.succ
    have hp : signMean (fun z => φ (z + u)) b ≤ vertexExp (fun z => φ (z + u)) k t :=
      ih (φ := fun z => φ (z + u)) (rac_convex_shift hφ u) b hb
    have hc : ConvexOn ℝ Set.univ (fun z => φ (z - u)) := by
      simpa only [sub_eq_add_neg] using rac_convex_shift hφ (-u)
    have hm : signMean (fun z => φ (z - u)) b ≤ vertexExp (fun z => φ (z - u)) k t :=
      ih (φ := fun z => φ (z - u)) hc b hb
    have hu0 : 0 ≤ u := abs_nonneg _
    have hu1 : u ≤ 1 := ha 0
    have hl : 0 ≤ l := Finset.sum_nonneg fun j _ => abs_nonneg (b j)
    have ht0 : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hl)
    have ht1 : t < 1 := by
      have hh : l < (k : ℝ) + 1 := Nat.lt_floor_add_one l
      dsimp only [t]
      linarith only [hh]
    have hsum : (∑ j, |a j|) = u + l := by
      simpa only [u, l, b] using Fin.sum_univ_succ (fun j => |a j|)
    have hsplit : u + l = (u + t) + (k : ℝ) := by
      dsimp only [t]
      ring
    have hut : 0 ≤ u + t := add_nonneg hu0 ht0
    have hfloor : ⌊u + l⌋₊ = k + ⌊u + t⌋₊ := by
      apply rac_floor_eq <;> rw [Nat.cast_add]
      · linarith only [hsplit, Nat.floor_le hut]
      · linarith only [hsplit, Nat.lt_floor_add_one (u + t)]
    have hfrac : u + l - (⌊u + l⌋₊ : ℝ) = u + t - (⌊u + t⌋₊ : ℝ) := by
      rw [hfloor, Nat.cast_add]
      linarith only [hsplit]
    rw [hs', hsum, hfrac, hfloor]
    exact le_trans (div_le_div_of_nonneg_right (add_le_add hp hm) (by norm_num))
      (merge_two hφ k hu0 hu1 ht0 ht1)

private lemma rac_pascal_sum (k : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * f (j + 1)) +
      (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * f j) =
      ∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℝ) * f j := by
  let g : ℕ → ℝ := fun j => (k.choose j : ℝ) * f j
  have ht : (∑ j ∈ Finset.range (k + 1), g (j + 1)) + g 0 =
      ∑ j ∈ Finset.range (k + 1), g j := by
    calc
      _ = ∑ j ∈ Finset.range ((k + 1) + 1), g j := by
        rw [Finset.sum_range_succ' g (k + 1)] <;> ring
      _ = _ := by
        rw [Finset.sum_range_succ g (k + 1)]
        simp [g, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
  have hp (j : ℕ) : ((k + 1).choose (j + 1) : ℝ) * f (j + 1) =
      (k.choose j : ℝ) * f (j + 1) + g (j + 1) := by
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, g] <;> ring
  have hz (m : ℕ) : (m.choose 0 : ℝ) * f 0 = f 0 := by simp
  have hg0 : g 0 = f 0 := hz k
  rw [Finset.sum_range_succ' (fun j => ((k + 1).choose j : ℝ) * f j) (k + 1)]
  simp only [hp, Finset.sum_add_distrib, hz]
  rw [← ht, hg0] <;> ring

lemma signExp_eq_sum (φ : ℝ → ℝ) (k : ℕ) :
    signExp φ k = (1 / 2 ^ k) * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * φ (2 * j - k) := by
  induction k generalizing φ with
  | zero => simp [signExp]
  | succ k ih =>
    let f : ℕ → ℝ := fun j => φ (2 * (j : ℝ) - ((k : ℝ) + 1))
    have hplus (j : ℕ) : φ (2 * (j : ℝ) - (k : ℝ) + 1) = f (j + 1) := by
      simp only [f, Nat.cast_add, Nat.cast_one]
      congr 1 <;> ring
    have hminus (j : ℕ) : φ (2 * (j : ℝ) - (k : ℝ) - 1) = f j := by
      dsimp only [f]
      congr 1 <;> ring
    have hk : (2 : ℝ) ^ k ≠ 0 := by positivity
    simp only [signExp]
    rw [ih (fun z => φ (z + 1)), ih (fun z => φ (z - 1))]
    simp only [Nat.cast_succ, Nat.cast_mul, Nat.cast_ofNat, pow_succ, hplus, hminus]
    change _ = (1 / ((2 : ℝ) ^ k * 2)) *
      ∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℝ) * f j
    rw [← rac_pascal_sum k f]
    field_simp [hk] <;> ring


end QuantumRAC
