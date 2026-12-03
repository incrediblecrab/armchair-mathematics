```lean
namespace GateProduct

noncomputable section

set_option maxHeartbeats 1600000

private abbrev cubeEnum (α : Type*) [Fintype α] : Fintype (Cube α) := by
  classical
  exact inferInstanceAs (Fintype (α → Bool))

attribute [local instance 2100] cubeEnum

private theorem cf_def {α : Type*} [Fintype α] (f : Cube α → ℝ) (s : Finset α) :
    fourierCoeff f s = average (fun x => f x * character s x) := rfl

private theorem cube_card (α : Type*) [Fintype α] :
    Fintype.card (Cube α) = 2 ^ Fintype.card α := by
  classical
  simp [cubeEnum, Cube, Fintype.card_pi]

private theorem av_sum {α β : Type*} [Fintype α] [Fintype β]
    (v : β → α → ℝ) :
    average (fun x => ∑ j, v j x) = ∑ j, average (v j) := by
  classical
  unfold average
  rw [Finset.sum_comm, Finset.mul_sum]

private theorem av_left {α : Type*} [Fintype α] (c : ℝ) (v : α → ℝ) :
    average (fun x => c * v x) = c * average v := by
  unfold average
  rw [← Finset.mul_sum]
  ring

private theorem av_right {α : Type*} [Fintype α] (v : α → ℝ) (c : ℝ) :
    average (fun x => v x * c) = average v * c := by
  simp only [average, ← Finset.sum_mul, mul_assoc]

private theorem av_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    average (fun _ : α => c) = c := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α).ne'
  simp [average, nsmul_eq_mul, ← mul_assoc, hc]

private theorem av_swap {α β : Type*} [Fintype α] [Fintype β]
    (v : α → β → ℝ) :
    average (fun x => average (v x)) =
      average (fun y => average (fun x => v x y)) := by
  classical
  unfold average
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem card_le_cf {f : Cube ι → ℝ} {s : Finset ι}
    (hs : fourierCoeff f s ≠ 0) : s.card ≤ fourierDegree f := by
  classical
  unfold fourierDegree
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩

private theorem deg_le {f : Cube ι → ℝ} {d : ℕ}
    (h : ∀ s, fourierCoeff f s ≠ 0 → s.card ≤ d) : fourierDegree f ≤ d := by
  classical
  unfold fourierDegree
  apply Finset.sup_le
  intro s hs
  exact h s (Finset.mem_filter.mp hs).2

private theorem inversion (f : Cube ι → ℝ) (x : Cube ι) :
    f x = ∑ s : Finset ι, fourierCoeff f s * character s x := by
  classical
  have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι)).ne'
  have ker (y : Cube ι) :
      (∑ s : Finset ι, character s y * character s x) =
        if y = x then (Fintype.card (Cube ι) : ℝ) else 0 := by
    calc
      _ = ∏ i : ι, (1 + sign (y i) * sign (x i)) := by
        have hp : (Finset.univ : Finset ι).powerset = Finset.univ := by
          ext s
          simp
        rw [Finset.prod_one_add, hp]
        simp only [character, Finset.prod_mul_distrib]
      _ = _ := by
        split_ifs with h
        · subst y
          have h₂ (i : ι) : 1 + sign (x i) * sign (x i) = 2 := by
            cases hi : x i <;> norm_num [sign, hi]
          simp [h₂, cube_card]
        · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
            by_contra! he
            exact h (funext he)
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  symm
  calc
    _ = ∑ s : Finset ι, average (fun y => (f y * character s y) * character s x) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [cf_def]
      exact (av_right (fun y : Cube ι => f y * character s y) (character s x)).symm
    _ = average (fun y => ∑ s : Finset ι, (f y * character s y) * character s x) :=
      (av_sum _).symm
    _ = average (fun y => f y * (if y = x then (Fintype.card (Cube ι) : ℝ) else 0)) := by
      simp only [mul_assoc, ← Finset.mul_sum, ker]
    _ = f x := by
      have hh : (∑ y : Cube ι, f y *
          (if y = x then (Fintype.card (Cube ι) : ℝ) else 0)) =
          f x * (Fintype.card (Cube ι) : ℝ) := by simp [mul_ite]
      rw [average, hh]
      field_simp [hc]

private def flip {α : Type*} (r x : Cube α) : Cube α :=
  fun i => Bool.xor (r i) (x i)

private theorem flip_twice {α : Type*} (r x : Cube α) : flip r (flip r x) = x := by
  funext i
  cases hr : r i <;> cases hx : x i <;> simp [flip, hr, hx]

private theorem flip_comm {α : Type*} (r x : Cube α) : flip r x = flip x r := by
  funext i
  cases hr : r i <;> cases hx : x i <;> simp [flip, hr, hx]

private theorem av_flip (r : Cube ι) (v : Cube ι → ℝ) :
    average (fun x => v (flip r x)) = average v := by
  let e : Cube ι ≃ Cube ι :=
    { toFun := flip r, invFun := flip r,
      left_inv := flip_twice r, right_inv := flip_twice r }
  unfold average
  exact congrArg (fun z : ℝ => (Fintype.card (Cube ι) : ℝ)⁻¹ * z) (e.sum_comp v)

private theorem char_flip (s : Finset ι) (r x : Cube ι) :
    character s (flip r x) = character s r * character s x := by
  simp only [character, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases hr : r i <;> cases hx : x i <;> norm_num [flip, sign, hr, hx]

private theorem cf_flip (f : Cube ι → ℝ) (r : Cube ι) (s : Finset ι) :
    fourierCoeff (fun x => f (flip r x)) s = character s r * fourierCoeff f s := by
  simp only [cf_def]
  calc
    _ = average (fun x => f (flip r (flip r x)) * character s (flip r x)) :=
      (av_flip r (fun x => f (flip r x) * character s x)).symm
    _ = average (fun x => character s r * (f x * character s x)) := by
      apply congrArg average
      funext x
      rw [flip_twice, char_flip]
      ring
    _ = _ := av_left _ _

private theorem deg_flip (f : Cube ι → ℝ) (r : Cube ι) :
    fourierDegree (fun x => f (flip r x)) ≤ fourierDegree f := by
  apply deg_le
  intro s hs
  apply card_le_cf
  intro hz
  exact hs (by rw [cf_flip, hz, mul_zero])

private def row {α β : Type*} (x : Cube (α × β)) (i : α) : Cube β :=
  fun j => x (i,j)

private def word {α β : Type*} (b : Cube β → Bool) (x : Cube (α × β)) : Cube α :=
  fun i => b (row x i)

private def plug {α β : Type*} (f : Cube α → ℝ) (b : Cube β → Bool)
    (x : Cube (α × β)) : ℝ := f (word b x)

private theorem av_prod (v : ι → Cube κ → ℝ) :
    average (fun x : Cube (ι × κ) => ∏ i, v i (row x i)) = ∏ i, average (v i) := by
  classical
  let E : Cube (ι × κ) ≃ (ι → Cube κ) :=
    { toFun := row
      invFun := fun y p => y p.1 p.2
      left_inv := fun x => by funext p; cases p; rfl
      right_inv := fun _ => rfl }
  have hs : (∑ x : Cube (ι × κ), ∏ i, v i (row x i)) =
      ∏ i, ∑ z : Cube κ, v i z := by
    rw [Fintype.prod_sum]
    exact E.sum_comp (fun y => ∏ i, v i (y i))
  have hc : (Fintype.card (Cube (ι × κ)) : ℝ) =
      (Fintype.card (Cube κ) : ℝ) ^ Fintype.card ι := by
    rw [Fintype.card_congr E]
    simp [Fintype.card_pi]
  simp only [average, hs, hc, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, inv_pow]

private def fib (t : Finset (ι × κ)) (i : ι) : Finset κ :=
  Finset.univ.filter (fun j => (i,j) ∈ t)

private theorem char_mask (s : Finset ι) (x : Cube ι) :
    character s x = ∏ i : ι, if i ∈ s then sign (x i) else 1 := by
  symm
  calc
    _ = ∏ i ∈ s, (if i ∈ s then sign (x i) else 1) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ s)
      intro i _ hi
      exact if_neg hi
    _ = _ := Finset.prod_congr rfl (fun i hi => if_pos hi)

private theorem char_fib (t : Finset (ι × κ)) (x : Cube (ι × κ)) :
    character t x = ∏ i, character (fib t i) (row x i) := by
  classical
  rw [char_mask t, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [char_mask]
  simp [fib, row]

private theorem filter_self (s : Finset ι) :
    Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp

private theorem count_mask (s : Finset ι) :
    s.card = ∑ i : ι, if i ∈ s then 1 else 0 := by
  rw [← Finset.sum_filter, filter_self]
  simp

private theorem card_fib (t : Finset (ι × κ)) : t.card = ∑ i, (fib t i).card := by
  rw [count_mask t, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [count_mask]
  simp [fib]

private theorem cf_one {α : Type*} [Fintype α] (s : Finset α) :
    fourierCoeff (fun _ : Cube α => (1 : ℝ)) s = if s = ∅ then 1 else 0 := by
  classical
  have hh : fourierCoeff (fun _ : Cube α => (1 : ℝ)) s = (0 : ℝ)^s.card := by
    simpa [cf_def, CylinderCharge.density] using
      CylinderCharge.density_character (fun _ : α => 0) s
  rw [hh]
  by_cases hs : s = ∅
  · simp [hs]
  · have hn : s.card ≠ 0 := by simpa using hs
    simp [hs, hn]

private theorem plug_cf (f : Cube ι → ℝ) (b : Cube κ → Bool) (t : Finset (ι × κ)) :
    fourierCoeff (plug f b) t = ∑ s : Finset ι, fourierCoeff f s * ∏ i : ι,
      fourierCoeff (fun z : Cube κ => if i ∈ s then sign (b z) else 1) (fib t i) := by
  classical
  have mon (s : Finset ι) :
      average (fun x : Cube (ι × κ) => character s (word b x) * character t x) =
        ∏ i : ι, fourierCoeff (fun z : Cube κ => if i ∈ s then sign (b z) else 1)
          (fib t i) := by
    let V (i : ι) (z : Cube κ) :=
      (if i ∈ s then sign (b z) else 1) * character (fib t i) z
    calc
      _ = average (fun x : Cube (ι × κ) => ∏ i, V i (row x i)) := by
        apply congrArg average
        funext x
        rw [char_mask s (word b x), char_fib t x]
        simp only [V, Finset.prod_mul_distrib, word]
      _ = _ := by simpa only [cf_def, V] using av_prod V
  rw [cf_def (plug f b)]
  change average (fun x => f (word b x) * character t x) = _
  calc
    _ = average (fun x : Cube (ι × κ) => ∑ s : Finset ι,
        fourierCoeff f s * (character s (word b x) * character t x)) := by
      apply congrArg average
      funext x
      rw [inversion f (word b x), Finset.sum_mul]
      simp only [mul_assoc]
    _ = _ := by
      rw [av_sum]
      simp only [av_left, mon]

private theorem plug_deg (f : Cube ι → ℝ) (b : Cube κ → Bool) :
    fourierDegree (plug f b) ≤ fourierDegree f * fourierDegree (fun z => sign (b z)) := by
  classical
  apply deg_le
  intro t ht
  let w (s : Finset ι) (i : ι) :=
    fourierCoeff (fun z : Cube κ => if i ∈ s then sign (b z) else 1) (fib t i)
  have he : (∑ s : Finset ι, fourierCoeff f s * ∏ i, w s i) ≠ 0 := by
    simpa only [plug_cf, w] using ht
  obtain ⟨s, hs⟩ : ∃ s : Finset ι, fourierCoeff f s * (∏ i, w s i) ≠ 0 := by
    by_contra! hall
    exact he (Finset.sum_eq_zero fun s _ => hall s)
  have hf : fourierCoeff f s ≠ 0 := by intro h; simp [h] at hs
  have hn (i : ι) : w s i ≠ 0 := by
    intro h
    have hz : (∏ j, w s j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h
    exact hs (by rw [hz, mul_zero])
  calc
    t.card = ∑ i, (fib t i).card := card_fib t
    _ ≤ ∑ i : ι, if i ∈ s then fourierDegree (fun z => sign (b z)) else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ s
      · rw [if_pos hi]
        apply card_le_cf
        simpa [w, hi] using hn i
      · have hz : fib t i = ∅ := by
          by_contra hh
          simpa [w, hi, cf_one, hh] using hn i
        simp [hz, hi]
    _ = s.card * fourierDegree (fun z => sign (b z)) := by
      rw [← Finset.sum_filter, filter_self]
      simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_cf hf)

private def switched (f : Cube ι → ℝ) (b : Cube κ → Bool) (r : Cube ι)
    (x : Cube (ι × κ)) : ℝ :=
  plug (fun y => f (flip r y)) b (flip (fun p : ι × κ => r p.1) x)

private theorem local_avg (b : Cube κ → Bool) (i : ι) (j : κ) :
    average (fun x : Cube (ι × κ) => sign (b (row x i)) * sign (x (i,j))) =
      fourierCoeff (fun z => sign (b z)) {j} := by
  classical
  let V (k : ι) (z : Cube κ) := if k = i then sign (b z) * sign (z j) else 1
  have hp (x : Cube (ι × κ)) :
      (∏ k, V k (row x k)) = sign (b (row x i)) * sign (x (i,j)) := by
    rw [Finset.prod_eq_single i]
    · simp [V, row]
    · intro k _ h
      simp [V, h]
    · simp
  calc
    _ = average (fun x : Cube (ι × κ) => ∏ k, V k (row x k)) := by simp only [hp]
    _ = ∏ k, average (V k) := av_prod V
    _ = _ := by
      rw [Finset.prod_eq_single i]
      · simp [V, cf_def, character]
      · intro k _ h
        simp [V, h, av_const]
      · simp

private theorem switched_avg (f : Cube ι → ℝ) (b : Cube κ → Bool) (i : ι) (j : κ) :
    average (fun r : Cube ι => fourierCoeff (switched f b r) {(i,j)}) =
      fourierCoeff f {i} * fourierCoeff (fun z => sign (b z)) {j} := by
  classical
  have mp (r : Cube ι) : fourierCoeff (switched f b r) {(i,j)} =
      average (fun x : Cube (ι × κ) =>
        (f (flip r (word b x)) * sign (r i)) * sign (x (i,j))) := by
    calc
      _ = sign (r i) * fourierCoeff (plug (fun y => f (flip r y)) b) {(i,j)} := by
        change fourierCoeff (fun x : Cube (ι × κ) =>
          plug (fun y => f (flip r y)) b (flip (fun p : ι × κ => r p.1) x)) {(i,j)} = _
        rw [cf_flip]
        simp only [character, Finset.prod_singleton]
      _ = _ := by
        simp only [cf_def, character, Finset.prod_singleton, plug]
        rw [← av_left]
        apply congrArg average
        funext x
        ring
  have inner (z : Cube ι) : average (fun r => f (flip r z) * sign (r i)) =
      sign (z i) * fourierCoeff f {i} := by
    calc
      _ = fourierCoeff (fun r => f (flip z r)) {i} := by
        rw [cf_def]
        apply congrArg average
        funext r
        rw [flip_comm r z]
        simp [character]
      _ = _ := by simpa only [character, Finset.prod_singleton] using cf_flip f z {i}
  calc
    _ = average (fun x : Cube (ι × κ) => average (fun r : Cube ι =>
        (f (flip r (word b x)) * sign (r i)) * sign (x (i,j)))) := by
      simp_rw [mp]
      exact av_swap _
    _ = average (fun x : Cube (ι × κ) =>
        fourierCoeff f {i} * (sign (b (row x i)) * sign (x (i,j)))) := by
      apply congrArg average
      funext x
      rw [av_right, inner]
      change (sign (b (row x i)) * fourierCoeff f {i}) * sign (x (i,j)) = _
      ring
    _ = _ := by rw [av_left, local_avg]

theorem product_witness (f : Cube ι → ℝ) (g : Cube κ → ℝ)
    (hf : IsBoolean f) (hg : IsBoolean g) :
    ∃ h : Cube (ι × κ) → ℝ, IsBoolean h ∧
      fourierDegree h ≤ fourierDegree f * fourierDegree g ∧
      singletonSum f * singletonSum g ≤ singletonSum h := by
  classical
  let b (z : Cube κ) : Bool := decide (g z = -1)
  have hb : (fun z => sign (b z)) = g := by
    funext z
    rcases hg z with hz | hz <;> norm_num [b, sign, hz]
  have ha : average (fun r : Cube ι => singletonSum (switched f b r)) =
      singletonSum f * singletonSum g := by
    calc
      _ = ∑ p : ι × κ, average (fun r => fourierCoeff (switched f b r) {p}) :=
        av_sum _
      _ = ∑ i : ι, ∑ j : κ, fourierCoeff f {i} * fourierCoeff g {j} := by
        rw [Fintype.sum_prod_type]
        simp only [switched_avg, hb]
      _ = _ := by
        unfold singletonSum
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image (Finset.univ : Finset (Cube ι))
    (fun r => singletonSum (switched f b r)) Finset.univ_nonempty
  refine ⟨switched f b r, fun x => hf _, ?_, ?_⟩
  · calc
      _ ≤ fourierDegree (plug (fun y => f (flip r y)) b) :=
        deg_flip _ (fun p : ι × κ => r p.1)
      _ ≤ fourierDegree (fun y => f (flip r y)) * fourierDegree (fun z => sign (b z)) :=
        plug_deg _ _
      _ ≤ _ := by rw [hb]; exact Nat.mul_le_mul_right _ (deg_flip f r)
  · rw [← ha]
    calc
      _ ≤ average (fun _ : Cube ι => singletonSum (switched f b r)) := by
        unfold average
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu => hr u hu)
          (by positivity)
      _ = _ := av_const _

private def retag {α β : Type*} (e : α ≃ β) (f : Cube α → ℝ) (x : Cube β) : ℝ :=
  f (fun i => x (e i))

private theorem retag_cf (e : ι ≃ κ) (f : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff (retag e f) (s.map e.toEmbedding) = fourierCoeff f s := by
  classical
  let E : Cube κ ≃ Cube ι :=
    { toFun := fun x i => x (e i)
      invFun := fun y j => y (e.symm j)
      left_inv := fun x => by funext j; simp
      right_inv := fun y => by funext i; simp }
  simp only [cf_def, average]
  rw [Fintype.card_congr E]
  congr 1
  calc
    _ = ∑ x : Cube κ, f (E x) * character s (E x) := by
      apply Finset.sum_congr rfl
      intro x _
      simp [character, retag, E]
    _ = _ := E.sum_comp _

private theorem retag_deg (e : ι ≃ κ) (f : Cube ι → ℝ) :
    fourierDegree (retag e f) ≤ fourierDegree f := by
  classical
  apply deg_le
  intro t ht
  let s := t.map e.symm.toEmbedding
  have he : s.map e.toEmbedding = t := by
    ext j
    constructor
    · intro hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hi
      simpa using hy
    · intro hj
      refine Finset.mem_map.mpr ⟨e.symm j, ?_, by simp⟩
      exact Finset.mem_map.mpr ⟨j, hj, rfl⟩
  have hc := retag_cf e f s
  rw [he] at hc
  have hs : fourierCoeff f s ≠ 0 := by rwa [← hc]
  simpa [s] using card_le_cf hs

private theorem retag_sum (e : ι ≃ κ) (f : Cube ι → ℝ) :
    singletonSum (retag e f) = singletonSum f := by
  classical
  calc
    _ = ∑ i : ι, fourierCoeff (retag e f) {e i} :=
      (e.sum_comp (fun j => fourierCoeff (retag e f) {j})).symm
    _ = _ := by
      unfold singletonSum
      apply Finset.sum_congr rfl
      intro i _
      simpa using retag_cf e f {i}

private theorem powers {n : ℕ} (f : Cube (Fin n) → ℝ)
    (hf : IsBoolean f) (ha : 0 ≤ singletonSum f) (k : ℕ) :
    ∃ m : ℕ, ∃ g : Cube (Fin m) → ℝ, IsBoolean g ∧
      fourierDegree g ≤ (fourierDegree f)^(k+1) ∧
      (singletonSum f)^(k+1) ≤ singletonSum g := by
  classical
  induction k with
  | zero => exact ⟨n, f, hf, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨m, g, hg, hd, hl⟩ := ih
    obtain ⟨h, hh, hd', hl'⟩ := product_witness f g hf hg
    let e := Fintype.equivFin (Fin n × Fin m)
    refine ⟨_, retag e h, fun x => hh _, ?_, ?_⟩
    · calc
        _ ≤ fourierDegree h := retag_deg e h
        _ ≤ fourierDegree f * fourierDegree g := hd'
        _ ≤ fourierDegree f * (fourierDegree f)^(k+1) := Nat.mul_le_mul_left _ hd
        _ = _ := (pow_succ' _ (k+1)).symm
    · rw [retag_sum, pow_succ' (singletonSum f) (k+1)]
      exact (mul_le_mul_of_nonneg_left hl ha).trans hl'

theorem P_iff_sharp : P ↔ ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  constructor
  · rintro ⟨C, hC⟩ n f hf
    by_cases hz : fourierDegree f = 0
    · simpa [hz] using hC n f hf
    have hs : 0 < Real.sqrt (fourierDegree f) := Real.sqrt_pos.2
      (by exact_mod_cast Nat.pos_of_ne_zero hz)
    by_contra! bad
    have hr : 1 < singletonSum f / Real.sqrt (fourierDegree f) := by
      apply (lt_div_iff₀ hs).mpr
      simpa using bad
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max C 0) hr
    have hk' : max C 0 < (singletonSum f / Real.sqrt (fourierDegree f))^(k+1) := by
      refine hk.trans_le ?_
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg (le_trans zero_le_one hr.le) _) hr.le
    obtain ⟨m, g, hg, hd, hl⟩ := powers f hf (hs.le.trans bad.le) k
    have sq : ((Real.sqrt (fourierDegree f))^(k+1))^2 =
        (fourierDegree f : ℝ)^(k+1) := by
      rw [← pow_mul, Nat.mul_comm (k+1) 2, pow_mul, Real.sq_sqrt (by positivity)]
    have root : Real.sqrt (fourierDegree g) ≤ (Real.sqrt (fourierDegree f))^(k+1) := by
      calc
        _ ≤ Real.sqrt (((Real.sqrt (fourierDegree f))^(k+1))^2) := by
          apply Real.sqrt_le_sqrt
          rw [sq]
          exact_mod_cast hd
        _ = _ := Real.sqrt_sq (pow_nonneg hs.le _)
    have hb : (singletonSum f)^(k+1) ≤ max C 0 * (Real.sqrt (fourierDegree f))^(k+1) :=
      hl.trans ((hC m g hg).trans
        ((mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _)).trans
          (mul_le_mul_of_nonneg_left root (le_max_right C 0))))
    rw [div_pow] at hk'
    exact (not_lt_of_ge hb) ((lt_div_iff₀ (pow_pos hs _)).mp hk')
  · intro h
    exact ⟨1, fun n f hf => by simpa using h n f hf⟩

end
end GateProduct
```
