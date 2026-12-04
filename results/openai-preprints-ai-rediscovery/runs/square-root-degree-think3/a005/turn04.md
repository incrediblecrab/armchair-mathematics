```lean
namespace BiasPin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def atom (t : Finset ι) (b r : ι → ℝ) (x : Cube ι) : ℝ :=
  ∏ i, if i ∈ t then b i + r i * sign (x i) else 1

noncomputable def table (a : Finset ι → ℝ) (b r : ι → ℝ) (x : Cube ι) : ℝ :=
  ∑ t, a t * atom t b r x

noncomputable def raw (a : Finset ι → ℝ) : Cube ι → ℝ :=
  table a (fun _ => 0) (fun _ => 1)

noncomputable def gradient (a : Finset ι → ℝ) (b : ι → ℝ) (i : ι) : ℝ :=
  ∑ t : Finset ι, if i ∈ t then a t * ∏ j ∈ t.erase i, b j else 0

def factor (s t : Finset ι) (i : ι) (b r : ℝ) : ℝ :=
  if i ∈ s then (if i ∈ t then r else 0) else (if i ∈ t then b else 1)

noncomputable def moment (a : Finset ι → ℝ) (b r : ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ t, a t * ∏ i, factor s t i (b i) (r i)

private theorem asAvg {α : Type*} [Fintype α] (I : Fintype (Cube α))
    (f : Cube α → ℝ) (s : Finset α) :
    fourierCoeff f s = @average (Cube α) I (fun x => f x * character s x) := by
  unfold fourierCoeff
  exact congrArg (fun J : Fintype (Cube α) =>
    @average (Cube α) J (fun x => f x * character s x)) (Subsingleton.elim _ _)

private theorem mask_character (s : Finset ι) (x : Cube ι) :
    (∏ i, if i ∈ s then sign (x i) else 1) = character s x := by
  calc
    _ = ∏ i ∈ s, (if i ∈ s then sign (x i) else 1) := by
      symm
      exact Finset.prod_subset (Finset.subset_univ s) (fun i _ hi => if_neg hi)
    _ = _ := Finset.prod_congr rfl (fun i hi => if_pos hi)

set_option maxHeartbeats 3200000 in
private theorem coeff_atom (s t : Finset ι) (b r : ι → ℝ) :
    fourierCoeff (atom t b r) s = ∏ i, factor s t i (b i) (r i) := by
  classical
  have bit (i : ι) :
      (∑ u : Bool, (if i ∈ t then b i + r i * sign u else 1) *
        (if i ∈ s then sign u else 1)) = 2 * factor s t i (b i) (r i) := by
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
      simp [hs, ht, factor, sign] <;> ring
  have H : (∑ x : Cube ι, atom t b r x * character s x) =
      (2 : ℝ)^Fintype.card ι * ∏ i, factor s t i (b i) (r i) := by
    calc
      _ = ∑ x : Cube ι, ∏ i, ((if i ∈ t then b i + r i * sign (x i) else 1) *
          (if i ∈ s then sign (x i) else 1)) := by
        simp only [atom, Finset.prod_mul_distrib, mask_character]
      _ = ∏ i, ∑ u : Bool, ((if i ∈ t then b i + r i * sign u else 1) *
          (if i ∈ s then sign u else 1)) := by rw [Fintype.prod_sum]
      _ = _ := by simp only [bit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hc : (Fintype.card (Cube ι) : ℝ) = 2 ^ Fintype.card ι := by
    simp [Cube, Fintype.card_pi]
  rw [asAvg (inferInstance : Fintype (Cube ι)) (atom t b r) s]
  dsimp only [average]
  rw [H, hc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem coeff_table (a : Finset ι → ℝ) (b r : ι → ℝ) (s : Finset ι) :
    fourierCoeff (table a b r) s = moment a b r s := by
  classical
  calc
    _ = ∑ t, a t * fourierCoeff (atom t b r) s := by
      unfold fourierCoeff average table
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.mul_sum]
      ring
    _ = _ := by simp only [moment, coeff_atom]

theorem degree_table (a : Finset ι → ℝ) (b r : ι → ℝ) (d : ℕ)
    (hd : ∀ t, a t ≠ 0 → t.card ≤ d) : fourierDegree (table a b r) ≤ d := by
  classical
  unfold fourierDegree
  apply Finset.sup_le
  intro s hs
  have hn := (Finset.mem_filter.mp hs).2
  by_contra! big
  apply hn
  rw [coeff_table]
  unfold moment
  apply Finset.sum_eq_zero
  intro t _
  by_cases hz : a t = 0
  · simp [hz]
  have bad : ∃ i ∈ s, i ∉ t := by
    by_contra! h
    exact (not_le_of_gt big) ((Finset.card_le_card (show s ⊆ t by
      intro i hi
      exact h i hi)).trans (hd t hz))
  obtain ⟨i, his, hit⟩ := bad
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (show factor s t i (b i) (r i) = 0 by
    simp [factor, his, hit]), mul_zero]

theorem singleton_moment (a : Finset ι → ℝ) (b r : ι → ℝ) (i : ι) :
    moment a b r {i} = r i * gradient a b i := by
  classical
  unfold moment gradient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  let z (j : ι) := factor {i} t j (b j) (r j)
  by_cases hi : i ∈ t
  · have H : (∏ j, z j) = r i * ∏ j ∈ t.erase i, b j := by
      calc
        _ = ∏ j ∈ t, z j := by
          symm
          apply Finset.prod_subset (Finset.subset_univ t)
          intro j _ hj
          have hji : j ≠ i := fun e => hj (e ▸ hi)
          simp [z, factor, hj, hji]
        _ = z i * ∏ j ∈ t.erase i, z j := (Finset.mul_prod_erase t z hi).symm
        _ = _ := by
          rw [show z i = r i by simp [z, factor, hi]]
          congr 1
          apply Finset.prod_congr rfl
          intro j hj
          obtain ⟨hne, ht⟩ := Finset.mem_erase.mp hj
          simp [z, factor, hne, ht]
    change a t * (∏ j, z j) = _
    rw [H, if_pos hi]
    ring
  · have H : (∏ j, z j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [z, factor, hi])
    change a t * (∏ j, z j) = _
    rw [H, if_neg hi, mul_zero, mul_zero]

abbrev Ends := Bool × Bool

noncomputable def base (e : Ends) : ℝ := (sign e.1 + sign e.2) / 2
noncomputable def response (e : Ends) : ℝ := (sign e.1 - sign e.2) / 2

noncomputable def prob (b r : ℝ) (e : Ends) : ℝ :=
  (1 + sign e.1 * (b+r)) * (1 + sign e.2 * (b-r)) / 4

private theorem prob_nonneg (b r : ℝ) (h : |b| + |r| ≤ 1) (e : Ends) :
    0 ≤ prob b r e := by
  have H (v : Bool) (x : ℝ) (h₁ : -1 ≤ x) (h₂ : x ≤ 1) : 0 ≤ 1 + sign v * x := by
    cases v <;> simp [sign] <;> linarith
  have hb₁ := neg_abs_le b
  have hb₂ := le_abs_self b
  have hr₁ := neg_abs_le r
  have hr₂ := le_abs_self r
  exact div_nonneg (mul_nonneg (H e.1 _ (by linarith) (by linarith))
    (H e.2 _ (by linarith) (by linarith))) (by norm_num)

private theorem prob_mass (b r : ℝ) : ∑ e : Ends, prob b r e = 1 := by
  simp [Ends, Fintype.sum_prod_type, prob, sign] <;> ring

private theorem prob_base (b r : ℝ) : ∑ e : Ends, prob b r e * base e = b := by
  simp [Ends, Fintype.sum_prod_type, prob, base, sign] <;> ring

private theorem prob_response (b r : ℝ) : ∑ e : Ends, prob b r e * response e = r := by
  simp [Ends, Fintype.sum_prod_type, prob, response, sign] <;> ring

noncomputable def pinned (a : Finset ι → ℝ) (v : ι → Ends) : Cube ι → ℝ :=
  table a (fun i => base (v i)) (fun i => response (v i))

theorem pinned_boolean (a : Finset ι → ℝ) (hb : IsBoolean (raw a)) (v : ι → Ends) :
    IsBoolean (pinned a v) := by
  have act (e : Ends) (u : Bool) :
      base e + response e * sign u = sign (if u then e.2 else e.1) := by
    cases u <;> simp [base, response, sign] <;> ring
  intro x
  let y : Cube ι := fun i => if x i then (v i).2 else (v i).1
  have H : pinned a v x = raw a y := by
    simp only [pinned, raw, table, atom, act, zero_add, one_mul, y]
  rw [H]
  exact hb y

private theorem moment_mix (a : Finset ι → ℝ) (b r : ι → ℝ) (s : Finset ι) :
    (∑ v : ι → Ends, (∏ i, prob (b i) (r i) (v i)) *
      moment a (fun i => base (v i)) (fun i => response (v i)) s) = moment a b r s := by
  classical
  have localEq (t : Finset ι) (i : ι) :
      (∑ e : Ends, prob (b i) (r i) e * factor s t i (base e) (response e)) =
        factor s t i (b i) (r i) := by
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
      simp [factor, hs, ht, prob_mass, prob_base, prob_response]
  unfold moment
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  calc
    _ = a t * ∑ v : ι → Ends, ∏ i, (prob (b i) (r i) (v i) *
        factor s t i (base (v i)) (response (v i))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.prod_mul_distrib]
      ring
    _ = a t * ∏ i, ∑ e : Ends, prob (b i) (r i) e *
        factor s t i (base e) (response e) := by rw [Fintype.prod_sum]
    _ = _ := by simp only [localEq]

theorem realize_direction (a : Finset ι → ℝ) (hb : IsBoolean (raw a))
    (d : ℕ) (hd : ∀ t, a t ≠ 0 → t.card ≤ d)
    (b r : ι → ℝ) (hr : ∀ i, |b i| + |r i| ≤ 1) :
    ∃ v : ι → Ends, IsBoolean (pinned a v) ∧ fourierDegree (pinned a v) ≤ d ∧
      (∑ i, r i * gradient a b i) ≤ singletonSum (pinned a v) := by
  classical
  let W (v : ι → Ends) := ∏ i, prob (b i) (r i) (v i)
  let score (v : ι → Ends) :=
    ∑ i : ι, moment a (fun j => base (v j)) (fun j => response (v j)) {i}
  have mass : (∑ v, W v) = 1 := by
    dsimp only [W]
    rw [← Fintype.prod_sum]
    simp [prob_mass]
  have avg : (∑ v, W v * score v) = ∑ i, moment a b r {i} := by
    dsimp only [score, W]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => moment_mix a b r {i}
  obtain ⟨v, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ι → Ends))
    score Finset.univ_nonempty
  refine ⟨v, pinned_boolean a hb v, degree_table a _ _ d hd, ?_⟩
  calc
    _ = ∑ i, moment a b r {i} := by simp only [singleton_moment]
    _ = ∑ u, W u * score u := avg.symm
    _ ≤ ∑ u, W u * score v := Finset.sum_le_sum fun u hu =>
      mul_le_mul_of_nonneg_left (hmax u hu)
        (Finset.prod_nonneg fun i _ => prob_nonneg _ _ (hr i) (u i))
    _ = score v := by rw [← Finset.sum_mul, mass, one_mul]
    _ = singletonSum (pinned a v) := by simp only [score, singletonSum, pinned, coeff_table]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

noncomputable def row (s : Finset (ι × κ)) (i : ι) : Finset κ :=
  Finset.univ.filter fun j => (i,j) ∈ s

private noncomputable def rows : Finset (ι × κ) ≃ (ι → Finset κ) where
  toFun := row
  invFun := fun p => Finset.univ.filter fun v => v.2 ∈ p v.1
  left_inv := by intro s; ext ⟨i,j⟩; simp [row]
  right_inv := by intro p; funext i; ext j; simp [row]

noncomputable def slot (t : Finset ι) (i : ι) (c : Finset κ → ℝ) (w : Finset κ) : ℝ :=
  if i ∈ t then c w else if w = ∅ then 1 else 0

noncomputable def plug (a : Finset ι → ℝ) (c : Finset κ → ℝ) (s : Finset (ι × κ)) : ℝ :=
  ∑ t, a t * ∏ i, slot t i c (row s i)

private theorem contract (a : Finset ι → ℝ) (c : Finset κ → ℝ)
    (K : ι → Finset κ → ℝ) :
    (∑ u : Finset (ι × κ), plug a c u * ∏ i, K i (row u i)) =
      ∑ t, a t * ∏ i, (if i ∈ t then ∑ w, c w * K i w else K i ∅) := by
  classical
  have oneRow (t : Finset ι) (i : ι) :
      (∑ w, slot t i c w * K i w) =
        if i ∈ t then ∑ w, c w * K i w else K i ∅ := by
    by_cases h : i ∈ t <;> simp [slot, h, ite_mul]
  simp only [plug, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ u : Finset (ι × κ), ∏ i, (slot t i c (row u i) * K i (row u i)) := by
      simp only [Finset.prod_mul_distrib]
    _ = ∑ p : ι → Finset κ, ∏ i, (slot t i c (p i) * K i (p i)) :=
      (rows (ι := ι) (κ := κ)).sum_comp (fun p => ∏ i, (slot t i c (p i) * K i (p i)))
    _ = ∏ i, ∑ w, slot t i c w * K i w := by rw [Fintype.prod_sum]
    _ = _ := by simp only [oneRow]

theorem moment_plug (a : Finset ι → ℝ) (c : Finset κ → ℝ)
    (b r : ι × κ → ℝ) (s : Finset (ι × κ)) :
    moment (plug a c) b r s =
      ∑ t, a t * ∏ i, (if i ∈ t then
        moment c (fun j => b (i,j)) (fun j => r (i,j)) (row s i)
        else if row s i = ∅ then 1 else 0) := by
  classical
  let K (i : ι) (w : Finset κ) :=
    ∏ j, factor (row s i) w j (b (i,j)) (r (i,j))
  have sep (u : Finset (ι × κ)) :
      (∏ v, factor s u v (b v) (r v)) = ∏ i, K i (row u i) := by
    rw [Fintype.prod_prod_type]
    simp [K, factor, row]
  have zeroRow (i : ι) : K i ∅ = if row s i = ∅ then 1 else 0 := by
    by_cases h : row s i = ∅
    · simp [K, h, factor]
    · rw [if_neg h]
      obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [factor, hj])
  calc
    _ = ∑ u, plug a c u * ∏ i, K i (row u i) := by simp only [moment, sep]
    _ = _ := by rw [contract]; simp only [zeroRow, K, moment]

theorem raw_plug_boolean (a : Finset ι → ℝ) (c : Finset κ → ℝ)
    (ha : IsBoolean (raw a)) (hc : IsBoolean (raw c)) : IsBoolean (raw (plug a c)) := by
  classical
  intro x
  let K (i : ι) (w : Finset κ) := atom w (fun _ => 0) (fun _ => 1) (fun j => x (i,j))
  let y : Cube ι := fun i => decide (raw c (fun j => x (i,j)) = -1)
  have pick (i : ι) : raw c (fun j => x (i,j)) = sign (y i) := by
    rcases hc (fun j => x (i,j)) with h | h <;> norm_num [y, sign, h]
  have sep (u : Finset (ι × κ)) : atom u (fun _ => 0) (fun _ => 1) x =
      ∏ i, K i (row u i) := by
    simp only [atom, K, Fintype.prod_prod_type, row, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have one (i : ι) : K i ∅ = 1 := by simp [K, atom]
  have val (i : ι) : (∑ w, c w * K i w) = sign (y i) := pick i
  have eq : raw (plug a c) x = raw a y := by
    calc
      _ = ∑ u, plug a c u * ∏ i, K i (row u i) := by simp only [raw, table, sep]
      _ = _ := by rw [contract]; simp only [val, one, raw, table, atom, zero_add, one_mul]
  rw [eq]
  exact ha y

theorem cap_plug (a : Finset ι → ℝ) (c : Finset κ → ℝ) (d e : ℕ)
    (ha : ∀ t, a t ≠ 0 → t.card ≤ d) (hc : ∀ w, c w ≠ 0 → w.card ≤ e)
    (s : Finset (ι × κ)) (hs : plug a c s ≠ 0) : s.card ≤ d*e := by
  classical
  have count : (∑ i, (row s i).card) = s.card := by
    calc
      _ = ∑ i, ∑ j : κ, if (i,j) ∈ s then 1 else (0 : ℕ) := by simp [row]
      _ = ∑ v : ι × κ, if v ∈ s then 1 else (0 : ℕ) := by rw [Fintype.sum_prod_type]
      _ = _ := by simp
  by_contra! big
  apply hs
  apply Finset.sum_eq_zero
  intro t _
  by_cases hz : a t = 0
  · simp [hz]
  by_contra nz
  have live (i : ι) : slot t i c (row s i) ≠ 0 := by
    intro hi
    exact nz (by rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero])
  have each (i : ι) : (row s i).card ≤ if i ∈ t then e else 0 := by
    by_cases h : i ∈ t
    · rw [if_pos h]
      exact hc _ (by simpa [slot, h] using live i)
    · have hrow : row s i = ∅ := by
        by_contra hrow
        exact live i (by simp [slot, h, hrow])
      simp [hrow, h]
  apply (not_le_of_gt big)
  calc
    _ = ∑ i, (row s i).card := count.symm
    _ ≤ ∑ i, if i ∈ t then e else 0 := Finset.sum_le_sum fun i _ => each i
    _ = t.card * e := by simp
    _ ≤ _ := Nat.mul_le_mul_right e (ha t hz)

noncomputable def biasValue (a : Finset ι → ℝ) (b : ℝ) : ℝ :=
  moment a (fun _ => b) (fun _ => 1) ∅

noncomputable def absSlope (a : Finset ι → ℝ) (b : ℝ) : ℝ :=
  ∑ i, |gradient a (fun _ => b) i|

private theorem row_empty (i : ι) : row (∅ : Finset (ι × κ)) i = ∅ := by
  ext j
  simp [row]

private theorem row_single (i k : ι) (j : κ) :
    row {(i,j)} k = if k = i then {j} else ∅ := by
  by_cases h : k = i <;> ext l <;> simp [row, h, Prod.ext_iff]

theorem jet_plug (a : Finset ι → ℝ) (c : Finset κ → ℝ) (b : ℝ) :
    biasValue (plug a c) b = biasValue a (biasValue c b) ∧
    absSlope (plug a c) b = absSlope a (biasValue c b) * absSlope c b := by
  classical
  constructor
  · change moment (plug a c) _ _ ∅ = _
    rw [moment_plug]
    simp only [row_empty, if_true, biasValue, moment, factor, Finset.notMem_empty,
      if_false]
  · have chain (i : ι) (j : κ) :
        gradient (plug a c) (fun _ => b) (i,j) =
          gradient a (fun _ => biasValue c b) i * gradient c (fun _ => b) j := by
      let g := gradient c (fun _ => b) j
      have h : moment (plug a c) (fun _ => b) (fun _ => 1) {(i,j)} =
          moment a (fun _ => biasValue c b) (fun _ => g) {i} := by
        rw [moment_plug]
        unfold moment
        apply Finset.sum_congr rfl
        intro t _
        congr 1
        apply Finset.prod_congr rfl
        intro k _
        by_cases hk : k = i
        · subst k
          by_cases ht : i ∈ t
          · simp only [ht, if_true, row_single, factor, Finset.mem_singleton,
              eq_self, g]
            simpa only [moment, factor, Finset.mem_singleton, one_mul] using
              (singleton_moment c (fun _ => b) (fun _ => (1 : ℝ)) j)
          · simp [ht, row_single, factor]
        · by_cases ht : k ∈ t <;> simp [hk, ht, row_single, factor, biasValue, moment]
      simpa only [singleton_moment, one_mul, g, mul_comm (gradient c _ j)] using h
    calc
      absSlope (plug a c) b = ∑ i, ∑ j, |gradient a (fun _ => biasValue c b) i| *
          |gradient c (fun _ => b) j| := by
        simp only [absSlope, Fintype.sum_prod_type, chain, abs_mul]
      _ = _ := by simp only [absSlope, Finset.sum_mul, Finset.mul_sum] <;> exact Finset.sum_comm

private theorem avg_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (v : β → ℝ) : average (fun x => v (e x)) = average v := by
  dsimp only [average]
  rw [Fintype.card_congr e, e.sum_comp v]

set_option maxHeartbeats 1600000 in
private theorem move_to_fin {α : Type*} [Fintype α] (f : Cube α → ℝ)
    (hf : IsBoolean f) (d : ℕ) (hd : fourierDegree f ≤ d) :
    ∃ g : Cube (Fin (Fintype.card α)) → ℝ, IsBoolean g ∧
      fourierDegree g ≤ d ∧ singletonSum g = singletonSum f := by
  classical
  let e := Fintype.equivFin α
  let E : Cube (Fin (Fintype.card α)) ≃ Cube α :=
    { toFun := fun x i => x (e i)
      invFun := fun x j => x (e.symm j)
      left_inv := fun x => by funext j; simp
      right_inv := fun x => by funext i; simp }
  let g := fun x => f (E x)
  have coeff (s : Finset α) : fourierCoeff g (s.map e.toEmbedding) = fourierCoeff f s := by
    rw [asAvg (inferInstance : Fintype (Cube (Fin (Fintype.card α)))) g (s.map e.toEmbedding),
        asAvg (inferInstance : Fintype (Cube α)) f s]
    simpa [g, E, character] using
      avg_equiv E (fun x => f x * character s x)
  refine ⟨g, fun x => hf (E x), ?_, ?_⟩
  · unfold fourierDegree
    apply Finset.sup_le
    intro s hs
    let t := s.map e.symm.toEmbedding
    have back : t.map e.toEmbedding = s := by
      ext j
      simp [t]
    have hn : fourierCoeff f t ≠ 0 := by
      rw [← coeff t, back]
      exact (Finset.mem_filter.mp hs).2
    have hle : t.card ≤ fourierDegree f := by
      unfold fourierDegree
      exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    simpa only [t, Finset.card_map] using hle.trans hd
  · calc
      singletonSum g = ∑ i : α, fourierCoeff g {e i} :=
        (e.sum_comp (fun j => fourierCoeff g {j})).symm
      _ = singletonSum f := by
        unfold singletonSum
        apply Finset.sum_congr rfl
        intro i _
        simpa using coeff {i}

private theorem fair_of_bias (a : Finset ι → ℝ) (ha : IsBoolean (raw a))
    (d : ℕ) (hd : ∀ t, a t ≠ 0 → t.card ≤ d) (b : ℝ) (hb : |b| ≤ 1) :
    ∃ (n : ℕ) (f : Cube (Fin n) → ℝ), IsBoolean f ∧ fourierDegree f ≤ d ∧
      (1 - |b|) * absSlope a b ≤ singletonSum f := by
  classical
  let T := 1 - |b|
  let r (i : ι) := if 0 ≤ gradient a (fun _ => b) i then T else -T
  have hT : 0 ≤ T := sub_nonneg.mpr hb
  have hr (i : ι) : |b| + |r i| ≤ 1 := by
    have he : |r i| = T := by
      by_cases hi : 0 ≤ gradient a (fun _ => b) i <;> simp [r, hi, abs_of_nonneg hT]
    rw [he]
    dsimp only [T]
    linarith
  have value : (∑ i, r i * gradient a (fun _ => b) i) = T * absSlope a b := by
    unfold absSlope
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ gradient a (fun _ => b) i
    · simp [r, hi, abs_of_nonneg hi]
    · simp [r, hi, abs_of_neg (lt_of_not_ge hi)]
  obtain ⟨v, hv, dd, hl⟩ := realize_direction a ha d hd (fun _ => b) r hr
  obtain ⟨f, hf, df, sf⟩ := move_to_fin _ hv d dd
  refine ⟨_, f, hf, df, ?_⟩
  rw [sf, ← value]
  exact hl

/-- Pinning only the final leaves pays the loss `1 - |b|` once. -/
theorem fixed_bias_iterates {α : Type} [Fintype α] [DecidableEq α]
    (a : Finset α → ℝ) (ha : IsBoolean (raw a))
    (d : ℕ) (hd : ∀ t, a t ≠ 0 → t.card ≤ d) (b : ℝ)
    (hb : |b| ≤ 1) (fixed : biasValue a b = b) :
    ∀ (k : ℕ) (β : Type) [Fintype β] [DecidableEq β] (c : Finset β → ℝ) (e : ℕ),
      IsBoolean (raw c) → (∀ t, c t ≠ 0 → t.card ≤ e) → biasValue c b = b →
      ∃ (n : ℕ) (f : Cube (Fin n) → ℝ), IsBoolean f ∧ fourierDegree f ≤ d^k * e ∧
        (1 - |b|) * (absSlope a b ^ k * absSlope c b) ≤ singletonSum f := by
  intro k
  induction k with
  | zero =>
    intro β _ _ c e hc he _
    simpa only [pow_zero, one_mul] using fair_of_bias c hc e he b hb
  | succ k ih =>
    intro β _ _ c e hc he hfix
    obtain ⟨h₀,h₁⟩ := jet_plug a c b
    rw [hfix] at h₀ h₁
    have H := ih (α × β) (plug a c) (d*e)
      (raw_plug_boolean a c ha hc) (cap_plug a c d e hd he) (h₀.trans fixed)
    simpa only [pow_succ, h₁, mul_assoc] using H

private theorem sqrt_nat_power (d k : ℕ) :
    Real.sqrt ((d^k : ℕ) : ℝ) = Real.sqrt (d : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), ih, pow_succ]

theorem notP_of_fixed_bias {α : Type} [Fintype α] [DecidableEq α]
    (a : Finset α → ℝ) (ha : IsBoolean (raw a))
    (d : ℕ) (hd : ∀ t, a t ≠ 0 → t.card ≤ d) (hdpos : 0 < d) (b : ℝ)
    (hb : |b| < 1) (fixed : biasValue a b = b)
    (gain : Real.sqrt (d : ℝ) < absSlope a b) : ¬ P := by
  rintro ⟨C,hC⟩
  let K := max C 0
  have hK : 0 ≤ K := le_max_right _ _
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hdpos)
  have ht : 0 < 1 - |b| := sub_pos.mpr hb
  have upper (k : ℕ) :
      (1-|b|) * absSlope a b ^ (k+1) ≤ K * Real.sqrt (d : ℝ) ^ (k+1) := by
    obtain ⟨n,f,hf,df,hl⟩ :=
      fixed_bias_iterates a ha d hd b hb.le fixed k α a d ha hd fixed
    have hnat : fourierDegree f ≤ d^(k+1) := by simpa only [pow_succ] using df
    have hreal : (fourierDegree f : ℝ) ≤ ((d^(k+1) : ℕ) : ℝ) := by exact_mod_cast hnat
    calc
      _ ≤ singletonSum f := by simpa only [pow_succ] using hl
      _ ≤ C * Real.sqrt (fourierDegree f) := hC n f hf
      _ ≤ K * Real.sqrt (fourierDegree f) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ K * Real.sqrt ((d^(k+1) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hreal) hK
      _ = _ := by rw [sqrt_nat_power]
  let ρ := absSlope a b / Real.sqrt (d : ℝ)
  have hg : 1 < ρ := (one_lt_div hs).mpr gain
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (K / (1-|b|)) hg
  have H : ρ^(k+1) ≤ K / (1-|b|) := by
    apply (le_div_iff₀ ht).mpr
    dsimp only [ρ]
    rw [div_pow]
    calc
      _ = ((1-|b|) * absSlope a b ^ (k+1)) / Real.sqrt (d : ℝ) ^ (k+1) := by ring
      _ ≤ K := (div_le_iff₀ (pow_pos hs _)).mpr (upper k)
  have hinc : ρ^k ≤ ρ^(k+1) := by
    calc
      ρ^k = ρ^k * 1 := (mul_one _).symm
      _ ≤ ρ^k * ρ := mul_le_mul_of_nonneg_left hg.le (pow_nonneg (le_trans zero_le_one hg.le) k)
      _ = _ := (pow_succ ρ k).symm
  exact (not_lt_of_ge (hinc.trans H)) hk

def intFactor (s t : Finset ι) (i : ι) (p q : ℤ) : ℤ :=
  if i ∈ s then (if i ∈ t then q else 0) else (if i ∈ t then p else q)

def intMoment (z : Finset ι → ℤ) (p q : ℤ) (s : Finset ι) : ℤ :=
  ∑ t, z t * ∏ i, intFactor s t i p q

private theorem rational_moment (z : Finset ι → ℤ) (M p q : ℤ)
    (hq : 0 < q) (s : Finset ι) :
    moment (fun t => (z t : ℝ) / M) (fun _ => (p : ℝ) / q) (fun _ => 1) s =
      (intMoment z p q s : ℝ) / ((M * q ^ Fintype.card ι : ℤ) : ℝ) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have localFactor (t : Finset ι) (i : ι) :
      factor s t i ((p : ℝ) / q) 1 = (intFactor s t i p q : ℝ) / q := by
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
      simp [factor, intFactor, hs, ht, hq']
  simp only [moment, intMoment, localFactor, Int.cast_sum, Int.cast_mul, Int.cast_prod,
    Int.cast_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Finset.sum_div, div_mul_div_comm]

/-- Every hypothesis on the proposed gate is a finite integer test. `p/q` is
the sign mean, not the probability of `true`. The singleton test takes
absolute values before summing, so opposing partial derivatives do not cancel. -/
theorem notP_of_integer_gate {α : Type} [Fintype α] [DecidableEq α]
    (z : Finset α → ℤ) (M p q : ℤ) (d : ℕ)
    (hM : 0 < M) (hq : 0 < q) (hp : |p| < q) (hd : 0 < d)
    (bits : ∀ x : Cube α, QuarticSV.synth z x = -M ∨ QuarticSV.synth z x = M)
    (cap : ∀ t, z t ≠ 0 → t.card ≤ d)
    (fixed : intMoment z p q ∅ * q = p * (M * q ^ Fintype.card α))
    (gain : (d : ℤ) * (M * q ^ Fintype.card α)^2 <
      (∑ i : α, |intMoment z p q {i}|)^2) : ¬ P := by
  classical
  let a (t : Finset α) : ℝ := (z t : ℝ) / M
  let b : ℝ := (p : ℝ) / q
  let D : ℤ := M * q ^ Fintype.card α
  let A : ℤ := ∑ i : α, |intMoment z p q {i}|
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hDr : 0 < (D : ℝ) := by
    exact_mod_cast (show 0 < D from mul_pos hM (pow_pos hq _))
  have ha : IsBoolean (raw a) := by
    intro x
    have wal (t : Finset α) :
        atom t (fun _ => 0) (fun _ => 1) x = (QuarticSV.wal t x : ℝ) := by
      rw [atom, QuarticSV.wal, Int.cast_prod]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ t <;> cases hx : x i <;>
        norm_num [QuarticSV.bitWeight, hi, hx, sign]
    have val : raw a x = (QuarticSV.synth z x : ℝ) / M := by
      simp only [raw, table, a, wal, QuarticSV.synth, Int.cast_sum, Int.cast_mul,
        Finset.sum_div]
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [val]
    rcases bits x with h | h
    · left
      simp [h, hMr.ne']
    · right
      simp [h, hMr.ne']
  have hm (s : Finset α) :
      moment a (fun _ => b) (fun _ => 1) s = (intMoment z p q s : ℝ) / D :=
    rational_moment z M p q hq s
  apply notP_of_fixed_bias a ha d (fun t ht => cap t (fun hz => ht (by simp [a, hz]))) hd b
  · dsimp only [b]
    rw [abs_div, abs_of_pos hqr]
    apply (div_lt_iff₀ hqr).mpr
    rw [one_mul]
    exact_mod_cast hp
  · rw [biasValue, hm]
    apply (div_eq_div_iff hDr.ne' hqr.ne').mpr
    exact_mod_cast fixed
  · have hg (i : α) :
        gradient a (fun _ => b) i = (intMoment z p q {i} : ℝ) / D := by
      simpa only [singleton_moment, one_mul] using hm {i}
    have slope : absSlope a b = (A : ℝ) / D := by
      simp only [absSlope, hg, abs_div, abs_of_pos hDr, A,
        Int.cast_sum, Int.cast_abs, Finset.sum_div]
    have hA : 0 ≤ (A : ℝ) := by
      exact_mod_cast (show 0 ≤ A from Finset.sum_nonneg fun i _ => abs_nonneg _)
    have hgain : (d : ℝ) * (D : ℝ)^2 < (A : ℝ)^2 := by
      exact_mod_cast gain
    rw [slope]
    apply (lt_div_iff₀ hDr).mpr
    by_contra! h
    have hh := pow_le_pow_left₀ hA h 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hh
    exact (not_le_of_gt hgain) hh

end BiasPin
```
