```lean
namespace PairSeed

variable {I : Type} [Fintype I]

def bit (b : Bool) : ℕ := if b then 1 else 0

noncomputable def mass (f : (I → Bool) → Bool) : ℕ :=
  ∑ x, bit (f x)

noncomputable def diff (f : (I → Bool) → Bool) (i : I) (x : I → Bool) : Bool :=
  f x != f (flip x {i})

def Deg : ℕ → ((I → Bool) → Bool) → Prop
  | 0, f => ∀ x y, f x = f y
  | d+1, f => ∀ i, Deg d (diff f i)

noncomputable def active (f : (I → Bool) → Bool) : Finset I := by
  classical
  exact Finset.univ.filter fun i => ∃ x, f (flip x {i}) ≠ f x

theorem mem_active (f : (I → Bool) → Bool) (i : I) :
    i ∈ active f ↔ ∃ x, f (flip x {i}) ≠ f x := by
  classical
  simp [active]

theorem flip_insert_one (x : I → Bool) (B : Finset I) {i : I} (h : i ∉ B) :
    flip x (insert i B) = flip (flip x B) {i} := by
  classical
  funext k
  by_cases e : k = i
  · subst k; simp [flip, h]
  · simp [flip, e]

theorem flip_swap (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext k
  by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> simp [flip, ha, hb]

theorem project (f : (I → Bool) → Bool) (x : I → Bool) (B : Finset I) :
    f (flip x B) = f (flip x (B ∩ active f)) := by
  classical
  induction B using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i B hi ih =>
    by_cases ha : i ∈ active f
    · have ins : insert i B ∩ active f = insert i (B ∩ active f) := by
        ext k
        by_cases e : k = i <;> simp [e, ha]
      rw [ins, flip_insert_one x B hi,
        flip_insert_one x (B ∩ active f) (fun h => hi (Finset.mem_inter.mp h).1),
        flip_swap x B {i}, flip_swap x (B ∩ active f) {i}]
      exact ih _
    · have ins : insert i B ∩ active f = B ∩ active f := by
        ext k
        by_cases e : k = i <;> simp [e, ha]
      have neutral (y : I → Bool) : f (flip y {i}) = f y := by
        by_contra hn
        exact ha ((mem_active f i).mpr ⟨y, hn⟩)
      rw [ins, flip_insert_one x B hi, neutral, ih]

theorem constant_of_no_active (f : (I → Bool) → Bool) (h : active f = ∅)
    (x y : I → Bool) : f x = f y := by
  classical
  let B := Finset.univ.filter fun i => x i ≠ y i
  have move : flip x B = y := by
    funext i
    cases hx : x i <;> cases hy : y i <;> simp [flip, B, hx, hy]
  have idle : flip x ∅ = x := by funext i; simp [flip]
  have eq := project f x B
  rw [move, h, Finset.inter_empty, idle] at eq
  exact eq.symm

noncomputable def toggleEquiv (i : I) : (I → Bool) ≃ (I → Bool) where
  toFun x := flip x {i}
  invFun x := flip x {i}
  left_inv x := by
    classical
    funext k
    by_cases h : k = i <;> simp [flip, h]
  right_inv x := by
    classical
    funext k
    by_cases h : k = i <;> simp [flip, h]

theorem mass_diff_le (f : (I → Bool) → Bool) (i : I) :
    mass (diff f i) ≤ 2 * mass f := by
  classical
  have eq : (∑ x, bit (f (flip x {i}))) = mass f :=
    (toggleEquiv i).sum_comp (fun x => bit (f x))
  calc
    mass (diff f i) ≤ ∑ x, (bit (f x) + bit (f (flip x {i}))) := by
      apply Finset.sum_le_sum
      intro x _
      unfold diff
      cases f x <;> cases f (flip x {i}) <;> decide
    _ = 2 * mass f := by rw [Finset.sum_add_distrib, eq]; unfold mass; omega

theorem diff_true_of_active (f : (I → Bool) → Bool) {i : I} (hi : i ∈ active f) :
    ∃ x, diff f i x = true := by
  obtain ⟨x, hx⟩ := (mem_active f i).mp hi
  refine ⟨x, ?_⟩
  unfold diff
  cases h : f x <;> cases k : f (flip x {i}) <;> simp_all

theorem mass_full (f : (I → Bool) → Bool) (hc : ∀ x y, f x = f y)
    (hn : ∃ x, f x = true) : mass f = Fintype.card (I → Bool) := by
  classical
  obtain ⟨z, hz⟩ := hn
  have H (x) : f x = true := (hc x z).trans hz
  simp [mass, H, bit]

theorem support_bound {d : ℕ} (f : (I → Bool) → Bool) (hd : Deg d f)
    (hn : ∃ x, f x = true) : Fintype.card (I → Bool) ≤ 2^d * mass f := by
  classical
  induction d generalizing f with
  | zero => simp [mass_full f hd hn]
  | succ d ih =>
    by_cases ha : (active f).Nonempty
    · obtain ⟨i, hi⟩ := ha
      have lower := ih (diff f i) (hd i) (diff_true_of_active f hi)
      have upper := Nat.mul_le_mul_left (2^d) (mass_diff_le f i)
      rw [pow_succ, Nat.mul_assoc]
      exact lower.trans upper
    · rw [mass_full f (constant_of_no_active f (Finset.not_nonempty_iff_eq_empty.mp ha)) hn]
      have pos : 0 < 2^(d+1) := pow_pos (by decide) _
      nlinarith

def fee (b : Bool) : ℕ := if b then 1 else 3

theorem row (f : (I → Bool) → Bool) (x : I → Bool) :
    (∑ i, bit (diff f i x)) = sensitivityAt f x := by
  classical
  rw [sensitivityAt, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  unfold diff
  cases f x <;> cases f (flip x {i}) <;> decide

theorem column_fee (f : (I → Bool) → Bool) (i : I) :
    (∑ x, fee (f x) * bit (diff f i x)) = 2 * mass (diff f i) := by
  classical
  let c (x : I → Bool) := fee (f x) * bit (diff f i x)
  have pair (x : I → Bool) : c x + c (flip x {i}) = 4 * bit (diff f i x) := by
    have inv : flip (flip x {i}) {i} = x := (toggleEquiv i).left_inv x
    simp only [c, diff, inv]
    cases f x <;> cases f (flip x {i}) <;> decide
  have perm : (∑ x, c (flip x {i})) = ∑ x, c x := (toggleEquiv i).sum_comp c
  have eq := Finset.sum_congr (s₁ := (Finset.univ : Finset (I → Bool))) rfl
    (fun x _ => pair x)
  rw [Finset.sum_add_distrib, perm, ← Finset.mul_sum] at eq
  change (∑ x, c x) + (∑ x, c x) = 4 * mass (diff f i) at eq
  change (∑ x, c x) = 2 * mass (diff f i)
  omega

theorem fee_balance (f : (I → Bool) → Bool) :
    (∑ x, fee (f x) * sensitivityAt f x) = 2 * ∑ i, mass (diff f i) := by
  classical
  calc
    _ = ∑ x, ∑ i, fee (f x) * bit (diff f i x) := by
      simp_rw [← row, Finset.mul_sum]
    _ = ∑ i, ∑ x, fee (f x) * bit (diff f i x) := Finset.sum_comm
    _ = ∑ i, 2 * mass (diff f i) :=
      Finset.sum_congr rfl fun i _ => column_fee f i
    _ = _ := by rw [Finset.mul_sum]

theorem quartic_dimension (f : (I → Bool) → Bool) (hd : Deg 4 f)
    (h₀ : ∀ x, f x = false → sensitivityAt f x ≤ 2)
    (h₁ : ∀ x, f x = true → sensitivityAt f x ≤ 6) :
    (active f).card ≤ 24 ∧
    ((active f).card = 24 → ∀ x, f x = false → sensitivityAt f x = 2) := by
  classical
  let N := Fintype.card (I → Bool)
  have hn : 0 < N := Fintype.card_pos
  have low : (active f).card * N ≤ 8 * ∑ i, mass (diff f i) := by
    calc
      _ = ∑ _i ∈ active f, N := by simp
      _ ≤ ∑ i ∈ active f, 8 * mass (diff f i) := by
        apply Finset.sum_le_sum
        intro i hi
        exact support_bound (d := 3) (diff f i) (hd i) (diff_true_of_active f hi)
      _ ≤ ∑ i, 8 * mass (diff f i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := by rw [Finset.mul_sum]
  have cap (x : I → Bool) : fee (f x) * sensitivityAt f x ≤ 6 := by
    cases h : f x with
    | false => have hh := h₀ x h; simp only [fee, Bool.false_eq_true, ite_false]; omega
    | true => simpa [fee] using h₁ x h
  have high : (∑ x, fee (f x) * sensitivityAt f x) ≤ N * 6 := by
    calc
      _ ≤ ∑ _x : I → Bool, (6 : ℕ) := Finset.sum_le_sum fun x _ => cap x
      _ = _ := by simp [N]
  rw [fee_balance] at high
  constructor
  · by_contra! h
    have large := Nat.mul_le_mul_right N (show 25 ≤ (active f).card by omega)
    omega
  · intro hw x hx
    by_contra ne
    have sx := h₀ x hx
    have strict : fee (f x) * sensitivityAt f x < 6 := by
      simp [fee, hx]
      omega
    have lt : (∑ y, fee (f y) * sensitivityAt f y) < ∑ _y : I → Bool, (6 : ℕ) :=
      Finset.sum_lt_sum (fun y _ => cap y) ⟨x, Finset.mem_univ _, strict⟩
    rw [fee_balance] at lt
    have lt' : 2 * (∑ i, mass (diff f i)) < N * 6 := by simpa [N] using lt
    rw [hw] at low
    omega

noncomputable def singles (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

theorem mem_singles (f : (I → Bool) → Bool) (x : I → Bool) (i : I) :
    i ∈ singles f x ↔ f (flip x {i}) ≠ f x := by
  classical
  simp [singles]

noncomputable def edge (f : (I → Bool) → Bool) (y : I → Bool) (j : I) : ℕ :=
  if f (flip y {j}) ≠ f y then 1 else 0

theorem edge_row (f : (I → Bool) → Bool) (y : I → Bool) :
    (∑ j, edge f y j) = sensitivityAt f y := by
  classical
  rw [sensitivityAt, Finset.card_eq_sum_ones, Finset.sum_filter]
  rfl

theorem row_two (f : (I → Bool) → Bool) (y : I → Bool)
    (A B : Finset I) (hd : Disjoint A B) :
    (∑ j ∈ A, edge f y j) + (∑ j ∈ B, edge f y j) ≤ sensitivityAt f y := by
  classical
  rw [← Finset.sum_union hd, ← edge_row]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

noncomputable def twicePairs (f : (I → Bool) → Bool) (x : I → Bool) (T : Finset I) : ℕ :=
  ∑ i ∈ T, ∑ j ∈ T, edge f (flip x {i}) j

theorem pair_bound (f : (I → Bool) → Bool) (x : I → Bool) (hx : f x = false)
    (T : Finset I) (hd : Disjoint T (singles f x)) (u v : ℕ)
    (hu : ∀ y, f y = false → sensitivityAt f y ≤ u)
    (hv : ∀ y, f y = true → sensitivityAt f y ≤ v) :
    twicePairs f x T ≤ T.card * (u - (singles f x).card) + (singles f x).card * (v-1) := by
  classical
  let S := singles f x
  change _ ≤ T.card * (u - S.card) + S.card * (v-1)
  have no (i : I) (hi : i ∈ T) : f (flip x {i}) = false := by
    by_contra h
    exact Finset.disjoint_left.mp hd hi ((mem_singles f x i).2 (by simpa only [hx] using h))
  have yes (j : I) (hj : j ∈ S) : f (flip x {j}) = true := by
    have hh := (mem_singles f x j).1 hj
    cases e : f (flip x {j}) with
    | false => exact False.elim (hh (e.trans hx.symm))
    | true => rfl
  have rowi (i : I) (hi : i ∈ T) :
      (∑ j ∈ T, edge f (flip x {i}) j) + (∑ j ∈ S, edge f (flip x {i}) j) ≤ u :=
    (row_two f _ T S hd).trans (hu _ (no i hi))
  have rowj (j : I) (hj : j ∈ S) : (∑ i ∈ T, edge f (flip x {j}) i) ≤ v-1 := by
    have nj : j ∉ T := fun ht => Finset.disjoint_left.mp hd ht hj
    have dj : Disjoint T {j} := by simpa using nj
    have b := (row_two f (flip x {j}) T {j} dj).trans (hv _ (yes j hj))
    have inv : flip (flip x {j}) {j} = x := (toggleEquiv j).left_inv x
    have back : edge f (flip x {j}) j = 1 := by simp [edge, inv, yes j hj, hx]
    simp only [Finset.sum_singleton, back] at b
    omega
  have rect :
      (∑ i ∈ T, ∑ j ∈ S, edge f (flip x {i}) j) +
      (∑ j ∈ S, ∑ i ∈ T, edge f (flip x {j}) i) = T.card * S.card := by
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ i ∈ T, ∑ j ∈ S, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        unfold edge
        rw [flip_swap x {i} {j}, no i hi, yes j hj]
        cases f (flip (flip x {j}) {i}) <;> decide
      _ = _ := by simp
  have fs : (∑ i ∈ T, ∑ j ∈ T, edge f (flip x {i}) j) +
      (∑ i ∈ T, ∑ j ∈ S, edge f (flip x {i}) j) ≤ T.card * u := by
    simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      using Finset.sum_le_sum (s := T) (fun i hi => rowi i hi)
  have gs : (∑ j ∈ S, ∑ i ∈ T, edge f (flip x {j}) i) ≤ S.card * (v-1) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      using Finset.sum_le_sum (s := S) (fun j hj => rowj j hj)
  have ha : S.card ≤ u := hu x hx
  have split : T.card * (u - S.card) + T.card * S.card = T.card * u := by
    rw [← Nat.mul_add, Nat.sub_add_cancel ha]
  unfold twicePairs
  omega

theorem price_bound (f : (I → Bool) → Bool) (x : I → Bool)
    (A S : Finset I) (hSA : S ⊆ A)
    (proj : ∀ B, f (flip x B) = f (flip x (B ∩ A)))
    (w : Finset I → ℝ) (nn : ∀ B, 0 ≤ w B)
    (hit : ∀ B, 0 < w B → f (flip x B) ≠ f x)
    (load : ∀ i : I, (∑ B : Finset I, if i ∈ B then w B else 0) ≤ 1)
    (k : ℕ) (c : I → ℕ)
    (away : ∀ U ⊆ A \ S, f (flip x U) ≠ f x → k ≤ ∑ i ∈ U, c i) :
    (k : ℝ) * (∑ B, w B) ≤ ((S.card * k + ∑ i ∈ A \ S, c i : ℕ) : ℝ) := by
  classical
  let p (i : I) := if i ∈ S then k else c i
  have split : S ∪ (A \ S) = A := by
    ext i
    by_cases h : i ∈ S
    · simp [h, hSA h]
    · simp [h]
  have dis : Disjoint S (A \ S) := by
    apply Finset.disjoint_left.mpr
    intro i hi ht
    exact (Finset.mem_sdiff.mp ht).2 hi
  have budget : (∑ i ∈ A, p i) = S.card * k + ∑ i ∈ A \ S, c i := by
    calc
      _ = ∑ i ∈ S ∪ (A \ S), p i := by rw [split]
      _ = _ := by
        rw [Finset.sum_union dis]
        have l : (∑ i ∈ S, p i) = ∑ _i ∈ S, k :=
          Finset.sum_congr rfl fun i hi => by simp [p, hi]
        have r : (∑ i ∈ A \ S, p i) = ∑ i ∈ A \ S, c i :=
          Finset.sum_congr rfl fun i hi => by simp [p, (Finset.mem_sdiff.mp hi).2]
        simp [l, r]
  have cover (B : Finset I) (pos : 0 < w B) : k ≤ ∑ i ∈ B ∩ A, p i := by
    by_cases hs : ∃ i ∈ B ∩ A, i ∈ S
    · obtain ⟨i, hi, hS⟩ := hs
      have hh : p i ≤ ∑ j ∈ B ∩ A, p j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (p j)) hi
      simpa only [p, if_pos hS] using hh
    · have sub : B ∩ A ⊆ A \ S := fun i hi =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hi).2, fun h => hs ⟨i, hi, h⟩⟩
      have hh := hit B pos
      rw [proj B] at hh
      calc
        k ≤ ∑ i ∈ B ∩ A, c i := away _ sub hh
        _ = _ := Finset.sum_congr rfl fun i hi => by simp [p, (Finset.mem_sdiff.mp (sub hi)).2]
  have exchange (B : Finset I) :
      ((∑ i ∈ B ∩ A, p i : ℕ) : ℝ) * w B =
        ∑ i ∈ A, (p i : ℝ) * (if i ∈ B then w B else 0) := by
    have eq : B ∩ A = A.filter (fun i => i ∈ B) := by ext; simp [and_comm]
    rw [Nat.cast_sum, Finset.sum_mul, eq, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ B <;> simp [h]
  calc
    _ = ∑ B, (k : ℝ) * w B := Finset.mul_sum ..
    _ ≤ ∑ B, ((∑ i ∈ B ∩ A, p i : ℕ) : ℝ) * w B := by
      apply Finset.sum_le_sum
      intro B _
      by_cases pos : 0 < w B
      · apply mul_le_mul_of_nonneg_right _ (nn B)
        exact_mod_cast cover B pos
      · simp [(nn B).antisymm' (le_of_not_gt pos)]
    _ = ∑ B : Finset I, ∑ i ∈ A, (p i : ℝ) * (if i ∈ B then w B else 0) :=
      Finset.sum_congr rfl fun B _ => exchange B
    _ = ∑ i ∈ A, (p i : ℝ) * (∑ B : Finset I, if i ∈ B then w B else 0) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ A, (p i : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      simpa using mul_le_mul_of_nonneg_left (load i) (Nat.cast_nonneg (p i) : (0 : ℝ) ≤ p i)
    _ = _ := by exact_mod_cast budget

theorem neutral_size (f : (I → Bool) → Bool) (x : I → Bool) (U : Finset I)
    (neutral : ∀ i ∈ U, f (flip x {i}) = f x) (hit : f (flip x U) ≠ f x) :
    2 ≤ U.card := by
  classical
  by_contra! h
  have idle : flip x ∅ = x := by funext i; simp [flip]
  rcases Nat.eq_zero_or_pos U.card with hz | hp
  · exact hit (by rw [Finset.card_eq_zero.mp hz, idle])
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show U.card = 1 by omega)
    exact hit (neutral i (Finset.mem_singleton_self _))

theorem bounds (f : (I → Bool) → Bool) (x : I → Bool)
    (A S : Finset I) (hSA : S ⊆ A)
    (proj : ∀ B, f (flip x B) = f (flip x (B ∩ A)))
    (neutral : ∀ i ∈ A \ S, f (flip x {i}) = f x)
    (d : I → ℕ)
    (pairs : ∀ i ∈ A \ S, ∀ j ∈ A \ S, i ≠ j →
      f (flip x {i,j}) ≠ f x → 1 ≤ d i)
    (w : Finset I → ℝ) (nn : ∀ B, 0 ≤ w B)
    (hit : ∀ B, 0 < w B → f (flip x B) ≠ f x)
    (load : ∀ i : I, (∑ B : Finset I, if i ∈ B then w B else 0) ≤ 1) :
    2 * (∑ B, w B) ≤ ((S.card * 2 + (A \ S).card : ℕ) : ℝ) ∧
    6 * (∑ B, w B) ≤
      ((S.card * 6 + (A \ S).card * 2 + ∑ i ∈ A \ S, d i : ℕ) : ℝ) := by
  classical
  have size (U : Finset I) (sub : U ⊆ A \ S) (h : f (flip x U) ≠ f x) :
      2 ≤ U.card := neutral_size f x U (fun i hi => neutral i (sub hi)) h
  constructor
  · have hh := price_bound f x A S hSA proj w nn hit load 2 (fun _ => 1)
        (fun U sub h => by simpa using size U sub h)
    simpa using hh
  · have hh := price_bound f x A S hSA proj w nn hit load 6 (fun i => 2 + d i) (by
      intro U sub h
      by_cases eq : U.card = 2
      · obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp eq
        subst U
        have hi := sub (Finset.mem_insert_self i {j})
        have hj := sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
        have di := pairs i hi j hj hij h
        have dj := pairs j hj i hi hij.symm (by simpa only [Finset.pair_comm j i] using h)
        simp [hij]
        omega
      · have ge := size U sub h
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
        omega)
    simpa [Finset.sum_add_distrib, Nat.add_assoc] using hh

theorem quartic_two_six (f : (I → Bool) → Bool) (hd : Deg 4 f)
    (h₀ : ∀ y, f y = false → sensitivityAt f y ≤ 2)
    (h₁ : ∀ y, f y = true → sensitivityAt f y ≤ 6)
    (x : I → Bool) (hx : f x = false)
    (w : Finset I → ℝ) (nn : ∀ B, 0 ≤ w B)
    (hit : ∀ B, 0 < w B → f (flip x B) ≠ f x)
    (load : ∀ i : I, (∑ B : Finset I, if i ∈ B then w B else 0) ≤ 1) :
    (∑ B, w B) ≤ 12 ∧ (sensitivityAt f x = 2 → (∑ B, w B) ≤ 11) := by
  classical
  let A := active f
  let S := singles f x
  let T := A \ S
  let d (i : I) := ∑ j ∈ T, edge f (flip x {i}) j
  have sub : S ⊆ A := fun i hi => (mem_active f i).2 ⟨x, (mem_singles f x i).1 hi⟩
  have dis : Disjoint T S := Finset.disjoint_left.mpr fun i hi => (Finset.mem_sdiff.mp hi).2
  have neutral (i : I) (hi : i ∈ T) : f (flip x {i}) = f x := by
    by_contra h
    exact Finset.disjoint_left.mp dis hi ((mem_singles f x i).2 h)
  have pairs (i : I) (hi : i ∈ T) (j : I) (hj : j ∈ T) (hij : i ≠ j)
      (h : f (flip x {i,j}) ≠ f x) : 1 ≤ d i := by
    have pe : flip (flip x {i}) {j} = flip x {i,j} :=
      (flip_swap x {i} {j}).trans (flip_insert_one x {j} (i := i) (by simpa using hij)).symm
    have one : edge f (flip x {i}) j = 1 := by simp [edge, pe, neutral i hi, h]
    have lower : edge f (flip x {i}) j ≤ d i :=
      Finset.single_le_sum (fun k _ => Nat.zero_le (edge f (flip x {i}) k)) hj
    simpa only [one] using lower
  obtain ⟨p₂, p₆⟩ := bounds f x A S sub (project f x) neutral d pairs w nn hit load
  change 2 * (∑ B, w B) ≤ ((S.card * 2 + T.card : ℕ) : ℝ) at p₂
  change 6 * (∑ B, w B) ≤ ((S.card * 6 + T.card * 2 + twicePairs f x T : ℕ) : ℝ) at p₆
  have count := pair_bound f x hx T dis 2 6 h₀ h₁
  change twicePairs f x T ≤ T.card * (2 - S.card) + S.card * (6-1) at count
  obtain ⟨dim, full⟩ := quartic_dimension f hd h₀ h₁
  change A.card ≤ 24 at dim
  have ca : T.card + S.card = A.card := by
    rw [show T.card = A.card - S.card from Finset.card_sdiff_of_subset sub,
      Nat.sub_add_cancel (Finset.card_le_card sub)]
  have amax : S.card ≤ 2 := h₀ x hx
  have saturated (hs : S.card = 2) : (∑ B, w B) ≤ 11 := by
    have ep : twicePairs f x T ≤ 10 := by simpa [hs] using count
    have tot : S.card * 6 + T.card * 2 + twicePairs f x T ≤ 66 := by omega
    have ht : 6 * (∑ B, w B) ≤ 66 := p₆.trans (by exact_mod_cast tot)
    linarith
  refine ⟨?_, saturated⟩
  by_cases hs : S.card = 2
  · exact (saturated hs).trans (by norm_num)
  · have dim' : A.card ≤ 23 := by
      by_contra! hh
      exact hs (full (show A.card = 24 by omega) x hx)
    have tot : S.card * 2 + T.card ≤ 24 := by omega
    have ht : 2 * (∑ B, w B) ≤ 24 := p₂.trans (by exact_mod_cast tot)
    linarith

end PairSeed
```
