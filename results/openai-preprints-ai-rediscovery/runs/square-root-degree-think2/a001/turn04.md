```lean
namespace WeightedTensor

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
  simp [Fintype.card_pi]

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
    _ = _ := by simp [hc]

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

private theorem sumMask (s : Finset I) [DecidableEq I] (a : I → ℕ) :
    (∑ i : I, if i ∈ s then a i else 0) = ∑ i ∈ s, a i := by
  classical
  have h : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
  rw [← Finset.sum_filter, h]

private theorem cardRows (t : Finset (I × J)) : (∑ i, (fiber t i).card) = t.card := by
  classical
  calc
    _ = ∑ i, ∑ j, if (i,j) ∈ t then (1 : ℕ) else 0 := by simp [fiber]
    _ = ∑ p : I × J, if p ∈ t then (1 : ℕ) else 0 := by rw [Fintype.sum_prod_type]
    _ = _ := by simp [sumMask t (fun _ => 1)]

private theorem subDegree (g : Cube I → ℝ) (b : I → Cube J → Bool) (d : I → ℕ) (D : ℕ)
    (hb : ∀ i t, fourierCoeff (fun x => sign (b i x)) t ≠ 0 → t.card ≤ d i)
    (hc : ∀ s, fourierCoeff g s ≠ 0 → (∑ i ∈ s, d i) ≤ D) :
    fourierDegree (sub g b) ≤ D := by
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
    _ ≤ ∑ i : I, if i ∈ s then d i else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ s
      · rw [if_pos hi]
        exact hb i _ (by simpa [K, hi] using hk i)
      · have he : fiber t i = ∅ := by
          by_contra hn
          exact hk i (by simp [K, hi, hn])
        simp [hi, he]
    _ = _ := sumMask s d
    _ ≤ D := hc s (mul_ne_zero_iff.mp hs).1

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

private theorem tensorStep (g : Cube I → ℝ) (f : I → Cube J → ℝ)
    (hg : IsBoolean g) (hf : ∀ i, IsBoolean (f i)) (D : ℕ)
    (cap : ∀ s, fourierCoeff g s ≠ 0 → (∑ i ∈ s, fourierDegree (f i)) ≤ D) :
    ∃ h : Cube (I × J) → ℝ, IsBoolean h ∧ fourierDegree h ≤ D ∧
      (∑ i, fourierCoeff g {i} * singletonSum (f i)) ≤ singletonSum h := by
  classical
  let G (z : Cube I) := sub g (fun i => pick (f i) (z i))
  have entry (i : I) (j : J) :
      average (fun z : Cube I => fourierCoeff (G z) {(i,j)}) =
        fourierCoeff g {i} * fourierCoeff (f i) {j} := by
    let V (s : Finset I) (k : I) (u : Bool) : ℝ :=
      if k ∈ s then fourierCoeff (fun x => sign (pick (f k) u x)) (fiber {(i,j)} k)
      else if fiber {(i,j)} k = ∅ then 1 else 0
    have v (s : Finset I) (k : I) :
        average (V s k) =
          if k = i then (if k ∈ s then fourierCoeff (f k) {j} else 0)
          else (if k ∈ s then 0 else 1) := by
      by_cases he : k = i
      · subst k
        by_cases hm : i ∈ s <;>
          simp [average, V, singleFiber, hm, pickCoeff (f i) (hf i)] <;>
          norm_num [sign] <;> ring
      · by_cases hm : k ∈ s <;>
          simp [average, V, singleFiber, he, hm, pickCoeff (f k) (hf k)] <;>
          norm_num [sign] <;> ring
    have prod (s : Finset I) :
        (∏ k, average (V s k)) = if s = {i} then fourierCoeff (f i) {j} else 0 := by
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
        exact subCoeff g (fun i => pick (f i) (z i)) {(i,j)}
      _ = ∑ s, fourierCoeff g s * ∏ k, average (V s k) := by
        rw [meanMix]
        apply Finset.sum_congr rfl
        intro s _
        exact congrArg (fun r : ℝ => fourierCoeff g s * r) (meanProd (V s))
      _ = _ := by simp [prod, mul_ite]
  obtain ⟨z, hz⟩ := meanLeSome (fun z => singletonSum (G z))
  refine ⟨G z, fun x => hg _, subDegree _ _ _ D ?_ cap, ?_⟩
  · intro i t hn
    rw [pickCoeff (f i) (hf i)] at hn
    exact nzCard (f i) t (mul_ne_zero_iff.mp hn).2
  · refine le_trans (le_of_eq ?_) hz
    symm
    change average (fun z : Cube I => ∑ p : I × J, fourierCoeff (G z) {p}) = _
    rw [meanSum, Fintype.sum_prod_type]
    simp only [entry, singletonSum, Finset.mul_sum]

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

private theorem absStep (g : Cube I → ℝ) (f : I → Cube J → ℝ)
    (hg : IsBoolean g) (hf : ∀ i, IsBoolean (f i)) (D : ℕ)
    (cap : ∀ s, fourierCoeff g s ≠ 0 → (∑ i ∈ s, fourierDegree (f i)) ≤ D) :
    ∃ h : Cube (Fin (Fintype.card (I × J))) → ℝ, IsBoolean h ∧ fourierDegree h ≤ D ∧
      (∑ i, |fourierCoeff g {i}| * singletonSum (f i)) ≤ singletonSum h := by
  classical
  have align (i : I) : ∃ v : Cube J → ℝ, IsBoolean v ∧
      fourierDegree v = fourierDegree (f i) ∧
      fourierCoeff g {i} * singletonSum v = |fourierCoeff g {i}| * singletonSum (f i) := by
    by_cases ha : 0 ≤ fourierCoeff g {i}
    · exact ⟨f i, hf i, rfl, by rw [abs_of_nonneg ha]⟩
    · let v (x : Cube J) := -(f i x)
      have cf (s : Finset J) : fourierCoeff v s = -fourierCoeff (f i) s := by
        simp [fourierCoeff, v, average, Finset.sum_neg_distrib]
      refine ⟨v, ?_, ?_, ?_⟩
      · intro x
        rcases hf i x with h | h <;> simp [v,h]
      · simp [fourierDegree, cf]
      · simp [singletonSum, cf, abs_of_neg (lt_of_not_ge ha), Finset.sum_neg_distrib]
  choose v bv dv lv using align
  obtain ⟨u, bu, du, lu⟩ := tensorStep g v hg bv D (by simpa only [dv] using cap)
  obtain ⟨h, bh, dh, lh⟩ := copyFin u bu
  exact ⟨h, bh, dh.trans du, by simpa only [lv, lh] using lu⟩

private theorem dictator (i : I) :
    ∃ g : Cube I → ℝ, IsBoolean g ∧ fourierDegree g ≤ 1 ∧ singletonSum g = 1 := by
  classical
  let g (x : Cube I) := sign (x i)
  have cf (t : Finset I) : fourierCoeff g t = if t = {i} then 1 else 0 := by
    let B (k : I) (u : Bool) :=
      (if k = i then sign u else 1) * (if k ∈ t then sign u else 1)
    have bit (k : I) : average (B k) = if (k = i ↔ k ∈ t) then 1 else 0 := by
      by_cases hk : k = i
      · subst k
        by_cases hm : i ∈ t <;> norm_num [B, average, hm, sign]
      · by_cases hm : k ∈ t <;> norm_num [B, average, hk, hm, sign]
    calc
      _ = average (fun x : Cube I => ∏ k, B k (x k)) := by
        apply meanCongr
        intro x
        have hi : (∏ k : I, if k = i then sign (x k) else 1) = sign (x i) := by
          simpa only [Finset.mem_singleton, character, Finset.prod_singleton] using
            (charMask ({i} : Finset I) x).symm
        change sign (x i) * character t x = ∏ k, B k (x k)
        rw [charMask t]
        simp only [B, Finset.prod_mul_distrib, hi]
      _ = ∏ k, average (B k) := meanProd B
      _ = _ := by
        by_cases he : t = {i}
        · subst t
          simp [bit]
        · rw [if_neg he]
          obtain ⟨k, hk⟩ : ∃ k, ¬ (k = i ↔ k ∈ t) := by
            by_contra! hall
            exact he (Finset.ext fun k => by simpa using (hall k).symm)
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [bit,hk])
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x
    cases h : x i <;> simp [g, sign, h]
  · apply Finset.sup_le
    intro s hs
    by_cases h : s = {i}
    · simp [h]
    · exact ((Finset.mem_filter.mp hs).2 (by simp [cf,h])).elim
  · simp [singletonSum, cf]

private theorem seed {m j : ℕ} (hm : 0 < m) {T L A : ℝ} (hL : 1 < L)
    (hj : L^j ≤ T) (ht : T < L) :
    ∃ g : Cube (Fin m) → ℝ, IsBoolean g ∧ (fourierDegree g : ℝ) ≤ T^2 ∧
      A^j*T ≤ L*singletonSum g := by
  have hj0 : j = 0 := by
    cases j with
    | zero => rfl
    | succ j =>
      have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hL.le (n := j)) (le_trans zero_le_one hL.le)
      rw [pow_succ] at hj
      linarith
  subst j
  simp only [pow_zero] at hj ⊢
  obtain ⟨g, bg, dg, lg⟩ := dictator (⟨0, hm⟩ : Fin m)
  refine ⟨g, bg, ?_, ?_⟩
  · have h : (fourierDegree g : ℝ) ≤ 1 := by exact_mod_cast dg
    nlinarith only [h, hj, sq_nonneg (T-1)]
  · simpa [lg] using ht.le

private theorem build {n : ℕ} (hn : 0 < n) (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (r : Fin n → ℝ) (A B L : ℝ) (eqA : A = ∑ i, |fourierCoeff f {i}| * r i)
    (hA : 1 < A) (hB : 1 < B) (hL : 1 < L) (hr : ∀ i, 0 ≤ r i)
    (lo : ∀ i, 1 ≤ L*r i) (hi : ∀ i, B*r i ≤ 1)
    (cap : ∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, r i^2) ≤ 1) (k : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ (j : ℕ) (T : ℝ), L^j ≤ T → T ≤ B^k →
      ∃ g : Cube (Fin m) → ℝ, IsBoolean g ∧ (fourierDegree g : ℝ) ≤ T^2 ∧
        A^j*T ≤ L*singletonSum g := by
  classical
  have Lpos : 0 < L := zero_lt_one.trans hL
  have Bpos : 0 < B := zero_lt_one.trans hB
  induction k with
  | zero =>
    refine ⟨1, Nat.zero_lt_one, fun j T hj ht => seed Nat.zero_lt_one hL hj ?_⟩
    simpa using lt_of_le_of_lt ht (show B^0 < L by simpa using hL)
  | succ k ih =>
    obtain ⟨m, hm, ih⟩ := ih
    let m' := Fintype.card (Fin n × Fin m)
    have hm' : 0 < m' := by simpa [m'] using Nat.mul_pos hn hm
    refine ⟨m', hm', ?_⟩
    intro j T hj ht
    by_cases hsmall : T < L
    · exact seed hm' hL hj hsmall
    have hbig := le_of_not_gt hsmall
    have tpos : 0 < T := Lpos.trans_le hbig
    have low (i : Fin n) : L^(j-1) ≤ T*r i := by
      cases j with
      | zero =>
        simpa using (lo i).trans (mul_le_mul_of_nonneg_right hbig (hr i))
      | succ j =>
        change L^j ≤ T*r i
        calc
          L^j = L^j*1 := (mul_one _).symm
          _ ≤ L^j*(L*r i) := mul_le_mul_of_nonneg_left (lo i) (by positivity)
          _ = L^(j+1)*r i := by rw [pow_succ, mul_assoc]
          _ ≤ _ := mul_le_mul_of_nonneg_right hj (hr i)
    have high (i : Fin n) : T*r i ≤ B^k := by
      calc
        _ ≤ B^(k+1)*r i := mul_le_mul_of_nonneg_right ht (hr i)
        _ = B^k*(B*r i) := by rw [pow_succ, mul_assoc]
        _ ≤ B^k*1 := mul_le_mul_of_nonneg_left (hi i) (by positivity)
        _ = _ := mul_one _
    choose g bg dg lg using fun i => ih (j-1) (T*r i) (low i) (high i)
    have budget (s : Finset (Fin n)) (hs : fourierCoeff f s ≠ 0) :
        (∑ i ∈ s, fourierDegree (g i)) ≤ ⌊T^2⌋₊ := by
      apply Nat.le_floor
      push_cast
      calc
        _ ≤ ∑ i ∈ s, (T*r i)^2 := Finset.sum_le_sum fun i _ => dg i
        _ = T^2 * ∑ i ∈ s, r i^2 := by simp only [Finset.mul_sum, mul_pow]
        _ ≤ T^2*1 := mul_le_mul_of_nonneg_left (cap s hs) (sq_nonneg _)
        _ = _ := mul_one _
    obtain ⟨v, bv, dv, lv⟩ := absStep f g hf bg _ budget
    refine ⟨v, bv, ?_, ?_⟩
    · have h : (fourierDegree v : ℝ) ≤ (⌊T^2⌋₊ : ℝ) := by exact_mod_cast dv
      exact h.trans (Nat.floor_le (sq_nonneg T))
    · have aj : A^j ≤ A^(j-1)*A := by
        cases j with
        | zero => simpa using hA.le
        | succ j => simp [pow_succ]
      calc
        A^j*T ≤ (A^(j-1)*A)*T := mul_le_mul_of_nonneg_right aj tpos.le
        _ = (A^(j-1)*T) * ∑ i, |fourierCoeff f {i}| * r i := by rw [← eqA]; ring
        _ = ∑ i, |fourierCoeff f {i}| * (A^(j-1)*(T*r i)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ ≤ ∑ i, |fourierCoeff f {i}| * (L*singletonSum (g i)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (lg i) (abs_nonneg _)
        _ = L * ∑ i, |fourierCoeff f {i}| * singletonSum (g i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left lv Lpos.le

theorem notP_of_weighted {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i ∧ r i < 1)
    (cap : ∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, r i^2) ≤ 1)
    (gain : 1 < ∑ i, |fourierCoeff f {i}| * r i) : ¬ P := by
  classical
  rintro ⟨C, hC⟩
  have hn : 0 < n := by
    by_contra! hh
    have hn0 : n = 0 := by omega
    subst n
    simp at gain
    exact (not_lt_of_ge (zero_le_one : (0 : ℝ) ≤ 1)) gain
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨u, _, hu⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  let A := ∑ i, |fourierCoeff f {i}| * r i
  let L := 1 / r u + 1
  let B := 1 / r v
  have hL : 1 < L := by
    dsimp [L]
    linarith only [one_div_pos.mpr (hr u).1]
  have hB : 1 < B := (lt_div_iff₀ (hr v).1).mpr (by simpa using (hr v).2)
  have Lpos := zero_lt_one.trans hL
  have Bpos := zero_lt_one.trans hB
  have lo (i : Fin n) : 1 ≤ L*r i := by
    calc
      (1 : ℝ) = (1/r u)*r u := (div_mul_cancel₀ _ (hr u).1.ne').symm
      _ ≤ L*r u := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (hr u).1.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (hu i (Finset.mem_univ i)) Lpos.le
  have hi (i : Fin n) : B*r i ≤ 1 := by
    calc
      _ ≤ B*r v := mul_le_mul_of_nonneg_left (hv i (Finset.mem_univ i)) Bpos.le
      _ = _ := div_mul_cancel₀ _ (hr v).1.ne'
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (L * max C 1) (show 1 < A from gain)
  let T := L^j
  have tpos : 0 < T := pow_pos Lpos _
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt T hB
  obtain ⟨m, _, make⟩ :=
    build hn f hf r A B L rfl gain hB hL (fun i => (hr i).1.le) lo hi cap k
  obtain ⟨g, bg, dg, lg⟩ := make j T le_rfl hk.le
  have ds : Real.sqrt (fourierDegree g) ≤ T :=
    (Real.sqrt_le_sqrt dg).trans_eq (Real.sqrt_sq tpos.le)
  have bound : singletonSum g ≤ max C 1 * T := calc
    _ ≤ C * Real.sqrt (fourierDegree g) := hC m g bg
    _ ≤ max C 1 * Real.sqrt (fourierDegree g) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left ds (zero_le_one.trans (le_max_right _ _))
  nlinarith only [mul_lt_mul_of_pos_right hj tpos, lg, mul_le_mul_of_nonneg_left bound Lpos.le]

theorem P_iff_weighted : P ↔
    ∀ (n : ℕ) (f : Cube (Fin n) → ℝ), IsBoolean f → ∀ r : Fin n → ℝ,
      (∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, r i ^ 2) ≤ 1) →
      (∑ i, |fourierCoeff f {i}| * |r i|) ≤ 1 := by
  classical
  constructor
  · intro hP n f hf r cap
    by_contra! gain
    let a (i : Fin n) := |fourierCoeff f {i}|
    let w (i : Fin n) := if fourierCoeff f {i} = 0 then 0 else |r i|
    have hw (i : Fin n) : 0 ≤ w i ∧ w i ≤ 1 := by
      by_cases hi : fourierCoeff f {i} = 0
      · simp [w, hi]
      · have hs : |r i| ^ 2 ≤ (1 : ℝ) := by
          simpa only [sq_abs, Finset.sum_singleton] using cap {i} hi
        have hle : |r i| ≤ 1 := by nlinarith only [hs, sq_nonneg (|r i| - 1)]
        simpa only [w, if_neg hi] using And.intro (abs_nonneg (r i)) hle
    have wcap (s : Finset (Fin n)) (hs : fourierCoeff f s ≠ 0) :
        (∑ i ∈ s, w i ^ 2) ≤ 1 := by
      refine le_trans (Finset.sum_le_sum (g := fun i => r i ^ 2) ?_) (cap s hs)
      intro i _
      by_cases hi : fourierCoeff f {i} = 0 <;> simp [w, hi, sq_abs, sq_nonneg]
    let A := ∑ i, a i * w i
    have hA : 1 < A := by
      have e : A = ∑ i, |fourierCoeff f {i}| * |r i| := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : fourierCoeff f {i} = 0 <;> simp [a, w, hi]
      rwa [e]
    have hApos := zero_lt_one.trans hA
    obtain ⟨t, ht, ht1⟩ := exists_between
      (show 1 / A < 1 from (div_lt_iff₀ hApos).mpr (by simpa using hA))
    have ht0 : 0 < t := (one_div_pos.mpr hApos).trans ht
    have hsub := sub_pos.mpr ht1
    let b : ℝ := 1 / ((n : ℝ) + 2)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hden : 0 < (n : ℝ) + 2 := by linarith
    have hb : 0 < b := one_div_pos.mpr hden
    have hb1 : b < 1 := (div_lt_iff₀ hden).mpr (by linarith)
    have bcap (s : Finset (Fin n)) : (∑ _i ∈ s, b^2) ≤ 1 := by
      have hc : s.card ≤ n := by simpa using Finset.card_le_univ s
      have hc' : (s.card : ℝ) ≤ n := by exact_mod_cast hc
      calc
        _ = (s.card : ℝ) * b^2 := by simp [nsmul_eq_mul]
        _ ≤ (s.card : ℝ) * b := mul_le_mul_of_nonneg_left
          (by nlinarith only [mul_nonneg hb.le hsub.le, mul_nonneg hb.le (sub_nonneg.mpr hb1.le)])
          (Nat.cast_nonneg _)
        _ ≤ ((n : ℝ) + 2) * b := mul_le_mul_of_nonneg_right (by linarith only [hc']) hb.le
        _ = 1 := by dsimp only [b]; rw [mul_comm, div_mul_cancel₀ _ hden.ne']
    let u (i : Fin n) := t * w i + (1-t) * b
    have hu (i : Fin n) : 0 < u i ∧ u i < 1 := by
      refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg ht0.le (hw i).1) (mul_pos hsub hb), ?_⟩
      calc
        u i < t * 1 + (1-t) * 1 := add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left (hw i).2 ht0.le) (mul_lt_mul_of_pos_left hb1 hsub)
        _ = 1 := by ring
    have ucap (s : Finset (Fin n)) (hs : fourierCoeff f s ≠ 0) :
        (∑ i ∈ s, u i ^ 2) ≤ 1 := by
      calc
        _ ≤ ∑ i ∈ s, (t * w i ^ 2 + (1-t) * b^2) := by
          apply Finset.sum_le_sum
          intro i _
          dsimp only [u]
          nlinarith only [mul_nonneg (mul_nonneg ht0.le hsub.le) (sq_nonneg (w i - b))]
        _ = t * (∑ i ∈ s, w i ^ 2) + (1-t) * (∑ _i ∈ s, b^2) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ t * 1 + (1-t) * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (wcap s hs) ht0.le)
          (mul_le_mul_of_nonneg_left (bcap s) hsub.le)
        _ = 1 := by ring
    apply notP_of_weighted f hf u hu ucap _ hP
    calc
      1 < t * A := (div_lt_iff₀ hApos).mp ht
      _ = ∑ i, a i * (t * w i) := by
        dsimp only [A]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (mul_nonneg hsub.le hb.le)) (abs_nonneg _)
  · intro H
    refine ⟨1, ?_⟩
    intro n f hf
    rw [one_mul]
    by_cases hz : fourierDegree f = 0
    · have hc (i : Fin n) : fourierCoeff f {i} = 0 := by
        by_contra hi
        have h := nzCard f {i} hi
        simp [hz] at h
      simp [singletonSum, hc, hz]
    · let d : ℝ := Real.sqrt (fourierDegree f)
      have hd : 0 < d := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hz)
      have hd2 : d^2 = (fourierDegree f : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      have cap (s : Finset (Fin n)) (hs : fourierCoeff f s ≠ 0) :
          (∑ _i ∈ s, d⁻¹ ^ 2) ≤ 1 := by
        have hc : (s.card : ℝ) ≤ d^2 := by
          rw [hd2]
          exact_mod_cast nzCard f s hs
        calc
          _ = (s.card : ℝ) / d^2 := by simp [div_eq_mul_inv, inv_pow, nsmul_eq_mul]
          _ ≤ 1 := (div_le_iff₀ (pow_pos hd 2)).mpr (by simpa using hc)
      have bound := H n f hf (fun _ => d⁻¹) cap
      have h : (∑ i, |fourierCoeff f {i}|) / d ≤ 1 := by
        simpa only [abs_of_pos (inv_pos.mpr hd), div_eq_mul_inv, Finset.sum_mul] using bound
      change (∑ i, fourierCoeff f {i}) ≤ d
      calc
        _ ≤ ∑ i, |fourierCoeff f {i}| := Finset.sum_le_sum fun i _ => le_abs_self _
        _ ≤ d := by simpa using (div_le_iff₀ hd).mp h

end
end WeightedTensor
```
