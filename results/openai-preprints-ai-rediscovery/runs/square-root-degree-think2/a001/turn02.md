```lean
namespace SharpTensor

noncomputable section

open scoped Classical

set_option maxHeartbeats 2000000

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem meanCongr {A : Type*} {i j : Fintype A} {u v : A → ℝ}
    (h : ∀ x, u x = v x) : @average A i u = @average A j v := by
  cases Subsingleton.elim i j
  rw [funext h]

private theorem meanEquiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (v : B → ℝ) :
    average (fun x => v (e x)) = average v := by
  unfold average
  rw [Fintype.card_congr e, e.sum_comp v]

private theorem meanMix {A K : Type*} [Fintype A] [Fintype K]
    (w : K → ℝ) (v : K → A → ℝ) :
    average (fun x => ∑ k, w k * v k x) = ∑ k, w k * average (v k) := by
  classical
  unfold average
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum]
  ring

private theorem meanSum {A K : Type*} [Fintype A] [Fintype K]
    (v : K → A → ℝ) :
    average (fun x => ∑ k, v k x) = ∑ k, average (v k) := by
  simpa only [one_mul] using meanMix (fun _ : K => 1) v

private theorem meanProd {A K : Type*} [Fintype A] [Fintype K] [DecidableEq K]
    (v : K → A → ℝ) :
    average (fun x : K → A => ∏ k, v k (x k)) = ∏ k, average (v k) := by
  classical
  unfold average
  rw [← Fintype.prod_sum, Finset.prod_mul_distrib]
  simp [Fintype.card_pi, inv_pow]

private theorem meanLeSome {A : Type*} [Fintype A] [Nonempty A] (v : A → ℝ) :
    ∃ x, average v ≤ v x := by
  classical
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have hc : (Fintype.card A : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A).ne'
  refine ⟨x, ?_⟩
  calc
    _ ≤ (Fintype.card A : ℝ)⁻¹ * ∑ _y : A, v x :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hx) (by positivity)
    _ = _ := by simp [← mul_assoc, hc]

private theorem nzCard (f : Cube I → ℝ) (s : Finset I)
    (h : fourierCoeff f s ≠ 0) : s.card ≤ fourierDegree f := by
  classical
  unfold fourierDegree
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)

private theorem expansion (g : Cube I → ℝ) (x : Cube I) :
    (∑ s, fourierCoeff g s * character s x) = g x := by
  classical
  let c : ℝ := Fintype.card (Cube I)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube I)).ne'
  have kernel (y : Cube I) :
      (∑ s : Finset I, character s y * character s x) = if y = x then c else 0 := by
    calc
      _ = ∏ i, (1 + sign (y i) * sign (x i)) := by
        simp [Finset.prod_one_add, character, Finset.prod_mul_distrib]
      _ = _ := by
        split_ifs with he
        · subst y
          have bit (b : Bool) : 1 + sign b * sign b = 2 := by
            cases b <;> norm_num [sign]
          simp [bit, c, Cube, Fintype.card_pi]
        · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
            by_contra! hh
            exact he (funext hh)
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  calc
    _ = ∑ s : Finset I, c⁻¹ * ∑ y : Cube I, g y * (character s y * character s x) := by
      apply Finset.sum_congr rfl
      intro s _
      simp [fourierCoeff, average, c, mul_assoc, Finset.sum_mul]
    _ = c⁻¹ * ∑ y : Cube I, g y * ∑ s : Finset I, character s y * character s x := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = c⁻¹ * (g x * c) := by simp [kernel, mul_ite]
    _ = _ := by field_simp [hc]

private theorem oneCoeff (t : Finset J) :
    fourierCoeff (fun _ : Cube J => (1 : ℝ)) t = if t = ∅ then 1 else 0 := by
  classical
  by_cases h : t = ∅
  · subst t
    simpa [fourierCoeff, CylinderCharge.density] using
      CylinderCharge.density_character (fun _ : J => (0 : ℝ)) (∅ : Finset J)
  · have hn : t.card ≠ 0 := fun h' => h (Finset.card_eq_zero.mp h')
    simpa [fourierCoeff, CylinderCharge.density, h, hn] using
      CylinderCharge.density_character (fun _ : J => (0 : ℝ)) t

private def rows : Cube (I × J) ≃ (I → Cube J) where
  toFun x i j := x (i,j)
  invFun x p := x p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

private def fiber (t : Finset (I × J)) (i : I) : Finset J := by
  classical
  exact Finset.univ.filter (fun j => (i,j) ∈ t)

private theorem charMask [DecidableEq I] (s : Finset I) (x : Cube I) :
    character s x = ∏ i, if i ∈ s then sign (x i) else 1 := by
  classical
  symm
  calc
    _ = ∏ i ∈ s, (if i ∈ s then sign (x i) else 1) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ s)
      intro i _ hi
      simp [hi]
    _ = _ := Finset.prod_congr rfl fun i hi => if_pos hi

private theorem charRows (t : Finset (I × J)) (x : Cube (I × J)) :
    character t x = ∏ i, character (fiber t i) (rows x i) := by
  classical
  calc
    _ = ∏ p, if p ∈ t then sign (x p) else 1 := charMask _ _
    _ = ∏ i, ∏ j, if (i,j) ∈ t then sign (x (i,j)) else 1 := by
      rw [Fintype.prod_prod_type]
    _ = _ := by simp [charMask, fiber, rows]

private def sub (g : Cube I → ℝ) (b : I → Cube J → Bool) (x : Cube (I × J)) : ℝ :=
  g (fun i => b i (rows x i))

private theorem subCoeff [DecidableEq I] (g : Cube I → ℝ) (b : I → Cube J → Bool)
    (t : Finset (I × J)) :
    fourierCoeff (sub g b) t =
      ∑ s, fourierCoeff g s * ∏ i,
        if i ∈ s then fourierCoeff (fun x => sign (b i x)) (fiber t i)
        else if fiber t i = ∅ then 1 else 0 := by
  classical
  let B (i : I) (s : Finset I) (v : Cube J) :=
    (if i ∈ s then sign (b i v) else 1) * character (fiber t i) v
  have point (x : Cube (I × J)) :
      sub g b x * character t x =
        ∑ s, fourierCoeff g s * ∏ i, B i s (rows x i) := by
    change g (fun i => b i (rows x i)) * character t x = _
    rw [← expansion g (fun i => b i (rows x i)), charRows, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [charMask s]
    simp only [B, Finset.prod_mul_distrib, mul_assoc]
  calc
    _ = average (fun x : Cube (I × J) =>
        ∑ s, fourierCoeff g s * ∏ i, B i s (rows x i)) := by
      conv_lhs => unfold fourierCoeff
      exact meanCongr point
    _ = ∑ s, fourierCoeff g s * ∏ i, average (B i s) := by
      rw [meanMix]
      apply Finset.sum_congr rfl
      intro s _
      apply congrArg (fun r : ℝ => fourierCoeff g s * r)
      exact (meanEquiv rows (fun x : I → Cube J => ∏ i, B i s (x i))).trans
        (meanProd (fun i => B i s))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      apply congrArg (fun r : ℝ => fourierCoeff g s * r)
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ s
      · simp [B, hi, fourierCoeff]
      · simpa [B, hi, fourierCoeff] using oneCoeff (fiber t i)

private theorem sumMask (s : Finset I) [DecidableEq I] (a : ℕ) :
    (∑ i : I, if i ∈ s then a else 0) = s.card * a := by
  classical
  have h : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
  rw [← Finset.sum_filter, h]
  simp

private theorem cardRows (t : Finset (I × J)) : (∑ i, (fiber t i).card) = t.card := by
  classical
  calc
    _ = ∑ i, ∑ j, if (i,j) ∈ t then (1 : ℕ) else 0 := by
      simp [fiber]
    _ = ∑ p : I × J, if p ∈ t then (1 : ℕ) else 0 := by rw [Fintype.sum_prod_type]
    _ = _ := by simpa using sumMask t 1

private theorem subDegree (g : Cube I → ℝ) (b : I → Cube J → Bool) (d : ℕ)
    (hb : ∀ i t, fourierCoeff (fun x => sign (b i x)) t ≠ 0 → t.card ≤ d) :
    fourierDegree (sub g b) ≤ fourierDegree g * d := by
  classical
  apply Finset.sup_le
  intro t ht
  have h := (Finset.mem_filter.mp ht).2
  rw [subCoeff] at h
  let K (s : Finset I) (i : I) : ℝ :=
    if i ∈ s then fourierCoeff (fun x => sign (b i x)) (fiber t i)
    else if fiber t i = ∅ then 1 else 0
  change (∑ s, fourierCoeff g s * ∏ i, K s i) ≠ 0 at h
  obtain ⟨s, hs⟩ : ∃ s : Finset I, fourierCoeff g s * ∏ i, K s i ≠ 0 := by
    by_contra! hz
    exact h (Finset.sum_eq_zero fun s _ => hz s)
  have hk (i : I) : K s i ≠ 0 := fun hz =>
    (mul_ne_zero_iff.mp hs).2 (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  calc
    t.card = ∑ i, (fiber t i).card := (cardRows t).symm
    _ ≤ ∑ i : I, if i ∈ s then d else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ s
      · rw [if_pos hi]
        exact hb i _ (by simpa [K, hi] using hk i)
      · have he : fiber t i = ∅ := by
          by_contra hn
          exact hk i (by simp [K, hi, hn])
        simp [hi, he]
    _ = s.card * d := sumMask s d
    _ ≤ _ := Nat.mul_le_mul_right d (nzCard g s (mul_ne_zero_iff.mp hs).1)

private theorem xorCancel (z u : Bool) : Bool.xor z (Bool.xor z u) = u := by
  cases z <;> cases u <;> rfl

private def flipCube (z : Bool) : Cube J ≃ Cube J where
  toFun x j := Bool.xor z (x j)
  invFun x j := Bool.xor z (x j)
  left_inv x := funext fun j => xorCancel z (x j)
  right_inv x := funext fun j => xorCancel z (x j)

private theorem signXor (u v : Bool) : sign (Bool.xor u v) = sign u * sign v := by
  cases u <;> cases v <;> norm_num [sign]

private def pick (f : Cube J → ℝ) (z : Bool) (x : Cube J) : Bool := by
  classical
  exact Bool.xor z (decide (f (flipCube z x) = -1))

private theorem pickCoeff (f : Cube J → ℝ) (hf : IsBoolean f) (z : Bool) (t : Finset J) :
    fourierCoeff (fun x => sign (pick f z x)) t =
      sign z ^ (t.card + 1) * fourierCoeff f t := by
  classical
  have sb (x : Cube J) : sign (pick f z x) = sign z * f (flipCube z x) := by
    rw [pick, signXor]
    rcases hf (flipCube z x) with h | h <;>
      simp [h, sign, show (1 : ℝ) ≠ -1 by norm_num]
  have ch (x : Cube J) : character t (flipCube z x) = sign z ^ t.card * character t x := by
    simp [character, flipCube, signXor, Finset.prod_mul_distrib]
  have inv (x : Cube J) : flipCube z (flipCube z x) = x := (flipCube z).left_inv x
  calc
    _ = average (fun x => sign (pick f z (flipCube z x)) * character t (flipCube z x)) :=
      (meanEquiv (flipCube z) (fun x => sign (pick f z x) * character t x)).symm
    _ = average (fun x : Cube J => sign z ^ (t.card+1) * (f x * character t x)) := by
      apply meanCongr
      intro x
      rw [sb, inv, ch, pow_succ]
      ring
    _ = _ := by unfold fourierCoeff average; rw [← Finset.mul_sum]; ring

private theorem singleFiber [DecidableEq I] (i k : I) (j : J) :
    fiber ({(i,j)} : Finset (I × J)) k = if k = i then {j} else ∅ := by
  classical
  ext l
  by_cases h : k = i <;> simp [fiber, h, Prod.ext_iff]

private theorem tensorStep (g : Cube I → ℝ) (f : Cube J → ℝ)
    (hg : IsBoolean g) (hf : IsBoolean f) :
    ∃ h : Cube (I × J) → ℝ, IsBoolean h ∧
      fourierDegree h ≤ fourierDegree g * fourierDegree f ∧
      singletonSum g * singletonSum f ≤ singletonSum h := by
  classical
  let G (z : Cube I) := sub g (fun i => pick f (z i))
  have entry (i : I) (j : J) :
      average (fun z : Cube I => fourierCoeff (G z) {(i,j)}) =
        fourierCoeff g {i} * fourierCoeff f {j} := by
    let V (s : Finset I) (k : I) (u : Bool) : ℝ :=
      if k ∈ s then fourierCoeff (fun x => sign (pick f u x)) (fiber {(i,j)} k)
      else if fiber {(i,j)} k = ∅ then 1 else 0
    have v (s : Finset I) (k : I) :
        average (V s k) =
          if k = i then (if k ∈ s then fourierCoeff f {j} else 0)
          else (if k ∈ s then 0 else 1) := by
      by_cases he : k = i
      · subst k
        by_cases hm : i ∈ s <;>
          simp [average, V, singleFiber, hm, Fintype.sum_bool, pickCoeff f hf] <;>
          norm_num [sign] <;> ring
      · by_cases hm : k ∈ s <;>
          simp [average, V, singleFiber, he, hm, Fintype.sum_bool, pickCoeff f hf] <;>
          norm_num [sign] <;> ring
    have prod (s : Finset I) :
        (∏ k, average (V s k)) = if s = {i} then fourierCoeff f {j} else 0 := by
      by_cases he : s = {i}
      · subst s
        rw [if_pos rfl, Finset.prod_eq_single i]
        · simp [v]
        · intro k _ hki
          simp [v, hki]
        · simp
      · rw [if_neg he]
        obtain ⟨k, hk⟩ : ∃ k, ¬ (k ∈ s ↔ k = i) := by
          by_contra! hall
          exact he (Finset.ext fun k => by simpa using hall k)
        apply Finset.prod_eq_zero (Finset.mem_univ k)
        by_cases hki : k = i <;> by_cases hks : k ∈ s <;> simp_all [v]
    calc
      _ = average (fun z : Cube I => ∑ s, fourierCoeff g s * ∏ k, V s k (z k)) := by
        apply meanCongr
        intro z
        exact subCoeff g (fun i => pick f (z i)) {(i,j)}
      _ = ∑ s, fourierCoeff g s * ∏ k, average (V s k) := by
        rw [meanMix]
        apply Finset.sum_congr rfl
        intro s _
        exact congrArg (fun r : ℝ => fourierCoeff g s * r) (meanProd (V s))
      _ = _ := by simp [prod, mul_ite]
  obtain ⟨z, hz⟩ := meanLeSome (fun z => singletonSum (G z))
  refine ⟨G z, fun x => hg _, subDegree _ _ _ ?_, ?_⟩
  · intro i t hn
    rw [pickCoeff f hf] at hn
    exact nzCard f t (mul_ne_zero_iff.mp hn).2
  · refine le_trans (le_of_eq ?_) hz
    symm
    change average (fun z : Cube I => ∑ p : I × J, fourierCoeff (G z) {p}) = _
    rw [meanSum, Fintype.sum_prod_type]
    simp only [entry, singletonSum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm

private def pull (e : I ≃ J) : Cube J ≃ Cube I where
  toFun x i := x (e i)
  invFun x j := x (e.symm j)
  left_inv x := by funext j; simp
  right_inv x := by funext i; simp

private theorem copyCoeff (e : I ≃ J) (f : Cube I → ℝ) (s : Finset J) :
    fourierCoeff (fun x => f (pull e x)) s = fourierCoeff f (s.map e.symm.toEmbedding) := by
  classical
  calc
    _ = average (fun x : Cube J =>
          f (pull e x) * character (s.map e.symm.toEmbedding) (pull e x)) := by
      simp [fourierCoeff, character, pull]
    _ = _ := meanEquiv (pull e)
      (fun x : Cube I => f x * character (s.map e.symm.toEmbedding) x)

private theorem copyFin (f : Cube I → ℝ) (hf : IsBoolean f) :
    ∃ g : Cube (Fin (Fintype.card I)) → ℝ, IsBoolean g ∧
      fourierDegree g ≤ fourierDegree f ∧ singletonSum g = singletonSum f := by
  classical
  let e := Fintype.equivFin I
  refine ⟨fun x => f (pull e x), fun x => hf _, ?_, ?_⟩
  · apply Finset.sup_le
    intro s hs
    have h := (Finset.mem_filter.mp hs).2
    rw [copyCoeff] at h
    simpa using nzCard f _ h
  · calc
      _ = ∑ j, fourierCoeff f {e.symm j} := by simp [singletonSum, copyCoeff]
      _ = _ := e.symm.sum_comp (fun i => fourierCoeff f {i})

private theorem iterateGate {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (ha : 0 ≤ singletonSum f) (k : ℕ) :
    ∃ (m : ℕ) (g : Cube (Fin m) → ℝ), IsBoolean g ∧
      fourierDegree g ≤ fourierDegree f ^ (k+1) ∧
      singletonSum f ^ (k+1) ≤ singletonSum g := by
  induction k with
  | zero => exact ⟨n, f, hf, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨m, g, hg, hd, hl⟩ := ih
    obtain ⟨h, hh, dh, lh⟩ := tensorStep g f hg hf
    obtain ⟨v, hv, dv, lv⟩ := copyFin h hh
    refine ⟨_, v, hv, ?_, ?_⟩
    · rw [pow_succ _ (k+1)]
      exact dv.trans (dh.trans (Nat.mul_le_mul_right _ hd))
    · rw [lv, pow_succ _ (k+1)]
      exact (mul_le_mul_of_nonneg_right hl ha).trans lh

theorem P_iff_sharp : P ↔ ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  constructor
  · rintro ⟨C, hC⟩ n f hf
    by_contra! bad
    have hd : 0 < (fourierDegree f : ℝ) := by
      by_contra! h
      have hz := le_antisymm h (Nat.cast_nonneg _)
      have := hC n f hf
      rw [hz, Real.sqrt_zero, mul_zero] at this
      rw [hz, Real.sqrt_zero] at bad
      linarith
    have hr := Real.sqrt_pos.2 hd
    have ha := hr.trans bad
    have hratio : 1 < singletonSum f / Real.sqrt (fourierDegree f) :=
      (lt_div_iff₀ hr).2 (by simpa using bad)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max C 1) hratio
    cases k with
    | zero =>
      rw [pow_zero] at hk
      exact (not_lt_of_ge (le_max_right C 1)) hk
    | succ k =>
      obtain ⟨m, g, hg, dg, lg⟩ := iterateGate f hf ha.le k
      have he : Real.sqrt ((fourierDegree f : ℝ) ^ (k+1)) =
          Real.sqrt (fourierDegree f) ^ (k+1) := by
        calc
          _ = Real.sqrt ((Real.sqrt (fourierDegree f) ^ (k+1))^2) := by
            rw [← pow_mul, Nat.mul_comm (k+1) 2, pow_mul, Real.sq_sqrt hd.le]
          _ = _ := Real.sqrt_sq (by positivity)
      have bound : singletonSum f ^ (k+1) ≤ max C 1 * Real.sqrt (fourierDegree f) ^ (k+1) := by
        calc
          _ ≤ singletonSum g := lg
          _ ≤ C * Real.sqrt (fourierDegree g) := hC m g hg
          _ ≤ max C 1 * Real.sqrt (fourierDegree g) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
          _ ≤ max C 1 * Real.sqrt ((fourierDegree f : ℝ) ^ (k+1)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast dg))
              (le_trans zero_le_one (le_max_right _ _))
          _ = _ := by rw [he]
      rw [div_pow] at hk
      exact (not_lt_of_ge bound) ((lt_div_iff₀ (pow_pos hr _)).mp hk)
  · intro h
    exact ⟨1, fun n f hf => by simpa using h n f hf⟩

end
end SharpTensor
```
