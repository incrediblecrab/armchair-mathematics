```lean
namespace LoadRepair

variable {I K : Type} [Fintype K]

noncomputable def load (W : K → Finset I) (i : I) : ℕ :=
  ∑ k, if i ∈ W k then 1 else 0

def cost (W : K → Finset I) : ℕ := ∑ k, (W k).card

structure Feasible (f : (I → Bool) → Bool) (D : ℕ)
    (x : I → Bool) (W : K → Finset I) : Prop where
  base : f x = false
  hit : ∀ k, f (flip x (W k)) = true
  cap : ∀ i, load W i ≤ D

def Floor (f : (I → Bool) → Bool) (D N : ℕ) (K : Type) [Fintype K] : Prop :=
  ∀ y (V : K → Finset I), Feasible f D y V → N ≤ cost V

def Lost (f : (I → Bool) → Bool) (y : I → Bool) (B : Finset I) : Prop :=
  ¬ ∃ A ⊆ B, f (flip y A) = true

noncomputable def losses (f : (I → Bool) → Bool) (y : I → Bool)
    (W : K → Finset I) : ℕ :=
  ∑ k, if Lost f y (W k) then 1 else 0

private theorem add_recipient (x : I → Bool) (B : Finset I) (i : I)
    [DecidableEq I] (hi : i ∉ B) :
    flip (flip x {i}) (insert i B) = flip x B := by
  funext j
  by_cases h : j = i
  · subst j; simp [flip, hi]
  · simp [flip, h]

theorem complete_losses (f : (I → Bool) → Bool) (D : ℕ)
    (x : I → Bool) (W : K → Finset I) (pack : Feasible f D x W)
    (floor : Floor f D (cost W) K) (i : I) (neutral : f (flip x {i}) = false) :
    load W i ≤ losses f (flip x {i}) W := by
  classical
  let y := flip x {i}
  by_contra! short
  change losses f y W < load W i at short
  have repair (k : K) : ∃ A : Finset I,
      f (flip y A) = true ∧
      (∀ j, j ≠ i → j ∈ A → j ∈ W k) ∧
      (i ∈ A → Lost f y (W k)) ∧
      A.card + (if i ∈ W k then 1 else 0) ≤
        (W k).card + (if Lost f y (W k) then 1 else 0) := by
    by_cases hd : i ∈ W k
    · refine ⟨(W k).erase i, ?_, fun _ _ h => Finset.mem_of_mem_erase h, ?_, ?_⟩
      · change f (flip (flip x {i}) ((W k).erase i)) = true
        rw [_root_.Problem.Problem.N60Repair.shift_erase x (W k) hd, pack.hit]
      · intro h
        exact (Finset.notMem_erase i (W k) h).elim
      · rw [if_pos hd, Finset.card_erase_add_one hd]
        omega
    by_cases hl : Lost f y (W k)
    · refine ⟨insert i (W k), ?_, ?_, fun _ => hl, ?_⟩
      · change f (flip (flip x {i}) (insert i (W k))) = true
        rw [add_recipient x (W k) i hd, pack.hit]
      · intro j hji hj
        exact (Finset.mem_insert.mp hj).resolve_left hji
      · simp [hd, hl]
    · obtain ⟨A, hA, hit⟩ := Classical.not_not.mp (show ¬ ¬ _ from hl)
      refine ⟨A, hit, fun _ _ hj => hA hj, fun hi => (hd (hA hi)).elim, ?_⟩
      simpa [hd, hl] using Finset.card_le_card hA
  choose V hit outside placed sizes using repair
  have cap (j : I) : load V j ≤ D := by
    by_cases h : j = i
    · subst j
      refine le_trans (b := losses f y W) ?_ (short.le.trans (pack.cap i))
      unfold load losses
      apply Finset.sum_le_sum
      intro k _
      by_cases hv : i ∈ V k
      · simp [hv, placed k hv]
      · simp [hv]
    · refine le_trans (b := load W j) ?_ (pack.cap j)
      unfold load
      apply Finset.sum_le_sum
      intro k _
      by_cases hv : j ∈ V k
      · simp [hv, outside k j h hv]
      · simp [hv]
  have low := floor y V ⟨neutral, hit, cap⟩
  have balance := Finset.sum_le_sum (s := (Finset.univ : Finset K))
    (fun k _ => sizes k)
  simp only [Finset.sum_add_distrib] at balance
  change cost V + load W i ≤ cost W + losses f y W at balance
  omega

theorem minimize {f : (I → Bool) → Bool} {D : ℕ} {x : I → Bool}
    {W : K → Finset I} (p : Feasible f D x W) :
    ∃ (y : I → Bool) (V : K → Finset I), Feasible f D y V ∧ Floor f D (cost V) K := by
  classical
  let Q (n : ℕ) := ∃ (y : I → Bool) (V : K → Finset I), Feasible f D y V ∧ cost V = n
  have ex : ∃ n, Q n := ⟨_, x, W, p, rfl⟩
  obtain ⟨y,V,hy,e⟩ := Nat.find_spec ex
  refine ⟨y,V,hy,?_⟩
  intro z U hU
  rw [e]
  exact Nat.find_min' ex (show Q (cost U) from ⟨z,U,hU,rfl⟩)

theorem tight [DecidableEq I] {f : (I → Bool) → Bool} {D : ℕ} {x : I → Bool}
    {W : K → Finset I} (p : Feasible f D x W) (floor : Floor f D (cost W) K)
    (k : K) (i : I) (hi : i ∈ W k) : f (flip x ((W k).erase i)) = false := by
  classical
  cases hval : f (flip x ((W k).erase i)) with
  | false => rfl
  | true =>
    let V (j : K) := if j = k then (W j).erase i else W j
    have sub (j : K) : V j ⊆ W j := by
      by_cases h : j = k
      · simpa only [V, if_pos h] using Finset.erase_subset i (W j)
      · simp [V, h]
    have hit (j : K) : f (flip x (V j)) = true := by
      by_cases h : j = k
      · subst j; simpa [V] using hval
      · simpa [V,h] using p.hit j
    have cap (a : I) : load V a ≤ D := by
      refine le_trans (b := load W a) ?_ (p.cap a)
      unfold load
      apply Finset.sum_le_sum
      intro j _
      by_cases h : a ∈ V j
      · simp [h, sub j h]
      · simp [h]
    have ltj : (V k).card < (W k).card := by
      simp only [V, if_pos rfl]
      have := Finset.card_erase_add_one hi
      omega
    have lt : cost V < cost W := Finset.sum_lt_sum
      (fun j _ => Finset.card_le_card (sub j)) ⟨k,Finset.mem_univ _,ltj⟩
    exact (lt.not_ge (floor x V ⟨p.base,hit,cap⟩)).elim

variable [Fintype I]

private theorem tally_on (W : K → Finset I) (S : Finset I) [DecidableEq I] :
    (∑ i ∈ S, load W i) = ∑ k, (W k ∩ S).card := by
  classical
  unfold load
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have h : S.filter (fun i => i ∈ W k) = W k ∩ S := by
    ext i
    simp [and_comm]
  calc
    _ = ∑ _i ∈ S.filter (fun i => i ∈ W k), (1 : ℕ) := by
      rw [Finset.sum_filter] <;> apply Finset.sum_congr rfl <;>
        intro i _ <;> by_cases hi : i ∈ W k <;> simp [hi]
    _ = _ := by simp [h]

theorem four_bound [DecidableEq I] (W T : K → Finset I) (S : Finset I) (D v : ℕ)
    (cap : ∀ i, load W i ≤ D)
    (small : ∀ k, 2 ≤ (W k).card + (W k ∩ S).card)
    (endpoint : ∀ k, (W k).card + (T k).card ≤ v)
    (transfer : ∀ i, i ∉ S → load W i ≤ load T i) :
    4 * Fintype.card K ≤ v * Fintype.card K + 3 * (D * S.card) := by
  classical
  let N := ∑ k, (W k).card
  let a := ∑ i ∈ S, load W i
  let L := ∑ k, (T k).card
  have total (U : K → Finset I) :
      (∑ i, load U i) = ∑ k, (U k).card := by
    simpa using tally_on U Finset.univ
  have single : a ≤ D * S.card := by
    calc
      a ≤ ∑ _i ∈ S, D := Finset.sum_le_sum fun i _ => cap i
      _ = _ := by simp [Nat.mul_comm]
  have size : 2 * Fintype.card K ≤ N + a := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset K)) (fun k _ => small k)
    rw [Finset.sum_add_distrib, ← tally_on W S] at h
    simpa [N, a, Nat.mul_comm] using h
  have vertices : N + L ≤ v * Fintype.card K := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset K)) (fun k _ => endpoint k)
    simpa [N, L, Finset.sum_add_distrib, Nat.mul_comm] using h
  have assign : N ≤ a + L := by
    have per (i : I) : load W i ≤
        (if i ∈ S then load W i else 0) + load T i := by
      by_cases hi : i ∈ S
      · simp [hi]
      · simpa [hi] using transfer i hi
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => per i)
    rw [Finset.sum_add_distrib, total W, total T, ← Finset.sum_filter] at h
    have hs : Finset.univ.filter (fun i => i ∈ S) = S := by ext; simp
    simpa only [hs] using h
  omega

theorem endpoint_count [DecidableEq I] (f : (I → Bool) → Bool) (D v : ℕ)
    (x : I → Bool) (W : K → Finset I)
    (pack : Feasible f D x W) (floor : Floor f D (cost W) K)
    (trueCap : ∀ y, f y = true → sensitivityAt f y ≤ v) :
    4 * Fintype.card K ≤ v * Fintype.card K + 3 * (D * sensitivityAt f x) := by
  classical
  let S := Finset.univ.filter fun i => f (flip x {i}) ≠ f x
  let T (k : K) := Finset.univ.filter fun i => Lost f (flip x {i}) (W k)
  have memS (i : I) : i ∈ S ↔ f (flip x {i}) ≠ f x := by simp [S]
  have memT (k : K) (i : I) : i ∈ T k ↔ Lost f (flip x {i}) (W k) := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  have small (k : K) : 2 ≤ (W k).card + (W k ∩ S).card := by
    by_cases h : 2 ≤ (W k).card
    · omega
    have ne : W k ≠ ∅ := by
      intro e
      have eq : flip x (W k) = x := by rw [e]; funext j; simp [flip]
      have contra := pack.hit k
      simp [eq, pack.base] at contra
    have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ne)
    have one : (W k).card = 1 := by omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp one
    have hs : i ∈ S := (memS i).mpr (by rw [← hi, pack.hit k, pack.base]; decide)
    have both : (W k ∩ S).Nonempty :=
      ⟨i, Finset.mem_inter.mpr ⟨by simp [hi], hs⟩⟩
    have := Finset.card_pos.mpr both
    omega
  have endpoint (k : K) : (W k).card + (T k).card ≤ v := by
    have disj : Disjoint (W k) (T k) := by
      apply Finset.disjoint_left.mpr
      intro i hd hl
      apply (memT k i).mp hl
      refine ⟨(W k).erase i, Finset.erase_subset _ _, ?_⟩
      rw [_root_.Problem.Problem.N60Repair.shift_erase x (W k) hd, pack.hit k]
    have sub : W k ∪ T k ⊆ Finset.univ.filter
        (fun i => f (flip (flip x (W k)) {i}) ≠ f (flip x (W k))) := by
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hi with hd | hl
      · have eq : flip (flip x (W k)) {i} = flip x ((W k).erase i) := by
          funext j
          by_cases hj : j = i
          · subst j; simp [flip, hd]
          · simp [flip, hj]
        rw [eq, tight pack floor k i hd, pack.hit k]
        decide
      · intro same
        have swap : flip (flip x (W k)) {i} = flip (flip x {i}) (W k) := by
          funext j
          by_cases ha : j ∈ W k <;> by_cases hb : j ∈ ({i} : Finset I) <;>
            simp only [flip, ha, hb, ite_true, ite_false]
        rw [swap] at same
        exact (memT k i).mp hl ⟨W k, Finset.Subset.rfl, same.trans (pack.hit k)⟩
    calc
      _ = (W k ∪ T k).card := (Finset.card_union_of_disjoint disj).symm
      _ ≤ sensitivityAt f (flip x (W k)) := Finset.card_le_card sub
      _ ≤ v := trueCap _ (pack.hit k)
  apply four_bound W T S D v pack.cap small endpoint
  intro i hi
  have same : f (flip x {i}) = f x := Classical.not_not.mp (fun h => hi ((memS i).mpr h))
  simpa only [load, losses, memT] using complete_losses f D x W pack floor i (same.trans pack.base)

theorem multiset_budget (f : (I → Bool) → Bool) (D u v : ℕ)
    (z : I → Bool) (U : K → Finset I) (p : Feasible f D z U)
    (falseCap : ∀ y, f y = false → sensitivityAt f y ≤ u)
    (trueCap : ∀ y, f y = true → sensitivityAt f y ≤ v) :
    4 * Fintype.card K ≤ v * Fintype.card K + 3 * (D * u) := by
  classical
  obtain ⟨x,W,pack,floor⟩ := minimize p
  have h := endpoint_count f D v x W pack floor trueCap
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3
    (Nat.mul_le_mul_left D (falseCap x pack.base))) _)

theorem integer_budget (f : (I → Bool) → Bool) (D u v : ℕ)
    (z : I → Bool) (B : K → Finset I) (m : K → ℕ) (base : f z = false)
    (hit : ∀ k, 0 < m k → f (flip z (B k)) = true)
    (cap : ∀ i, (∑ k, if i ∈ B k then m k else 0) ≤ D)
    (falseCap : ∀ y, f y = false → sensitivityAt f y ≤ u)
    (trueCap : ∀ y, f y = true → sensitivityAt f y ≤ v) :
    4 * (∑ k, m k) ≤ v * (∑ k, m k) + 3 * (D * u) := by
  classical
  let W : (Σ k, Fin (m k)) → Finset I := fun t => B t.1
  have p : Feasible f D z W := by
    refine ⟨base, ?_, ?_⟩
    · rintro ⟨k,t⟩
      exact hit k ((Nat.zero_le t.val).trans_lt t.isLt)
    · intro i
      unfold load
      rw [Fintype.sum_sigma]
      refine le_trans ?_ (cap i)
      apply Finset.sum_le_sum
      intro k _
      by_cases h : i ∈ B k <;> simp [W,h]
  simpa only [Fintype.card_sigma, Fintype.card_fin] using
    multiset_budget f D u v z W p falseCap trueCap

end LoadRepair

namespace LoadTransport

theorem real_budget {I K : Type} [Fintype K]
    (B : K → Finset I) (w : K → ℝ) (u v : ℕ)
    (hw : ∀ k, 0 ≤ w k)
    (cap : ∀ i, (∑ k, if i ∈ B k then w k else 0) ≤ 1)
    (budget : ∀ (D : ℕ) (m : K → ℕ),
      (∀ k, 0 < m k → 0 < w k) →
      (∀ i, (∑ k, if i ∈ B k then m k else 0) ≤ D) →
      4 * (∑ k, m k) ≤ v * (∑ k, m k) + 3 * (D * u)) :
    4 * (∑ k, w k) ≤ (v : ℝ) * (∑ k, w k) + 3 * (u : ℝ) := by
  classical
  let q : ℝ := ∑ k, w k
  change 4 * q ≤ (v : ℝ) * q + 3 * (u : ℝ)
  by_contra! bad
  have gap := sub_pos.mpr bad
  obtain ⟨D, hd⟩ := exists_nat_gt
    (4 * (Fintype.card K : ℝ) / (4 * q - ((v : ℝ) * q + 3 * (u : ℝ))))
  have large := (div_lt_iff₀ gap).mp hd
  let m (k : K) : ℕ := ⌊(D : ℝ) * w k⌋₊
  have upper (k : K) : (m k : ℝ) ≤ (D : ℝ) * w k :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg D) (hw k))
  have lower (k : K) : (D : ℝ) * w k ≤ (m k : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).le
  have supp (k : K) (hk : 0 < m k) : 0 < w k := by
    by_contra! hn
    have hz := le_antisymm hn (hw k)
    simp [m, hz] at hk
  have loadBound (i : I) : (∑ k, if i ∈ B k then m k else 0) ≤ D := by
    have cmp : (∑ k, if i ∈ B k then (m k : ℝ) else 0) ≤
        (D : ℝ) * (∑ k, if i ∈ B k then w k else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      by_cases h : i ∈ B k
      · simpa only [if_pos h] using upper k
      · simp [h]
    have bound : (∑ k, if i ∈ B k then (m k : ℝ) else 0) ≤ (D : ℝ) :=
      cmp.trans (by simpa using mul_le_mul_of_nonneg_left (cap i) (Nat.cast_nonneg D : (0:ℝ) ≤ D))
    exact_mod_cast bound
  have discrete := budget D m supp loadBound
  have realDiscrete : 4 * (∑ k, (m k : ℝ)) ≤
      (v : ℝ) * (∑ k, (m k : ℝ)) + 3 * ((D : ℝ) * (u : ℝ)) := by
    exact_mod_cast discrete
  have up : (∑ k, (m k : ℝ)) ≤ (D : ℝ) * q := by
    simpa only [q, Finset.mul_sum] using
      Finset.sum_le_sum (s := (Finset.univ : Finset K)) (fun k _ => upper k)
  have down : (D : ℝ) * q ≤ (∑ k, (m k : ℝ)) + (Fintype.card K : ℝ) := by
    simpa [q, Finset.mul_sum, Finset.sum_add_distrib] using
      Finset.sum_le_sum (s := (Finset.univ : Finset K)) (fun k _ => lower k)
  have vu := mul_le_mul_of_nonneg_left up (Nat.cast_nonneg v : (0:ℝ) ≤ v)
  nlinarith only [large, down, realDiscrete, vu]

theorem fractional_budget {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (z : I → Bool) (B : K → Finset I) (w : K → ℝ)
    (u v : ℕ) (base : f z = false) (hw : ∀ k, 0 ≤ w k)
    (hit : ∀ k, 0 < w k → f (flip z (B k)) = true)
    (cap : ∀ i, (∑ k, if i ∈ B k then w k else 0) ≤ 1)
    (falseCap : ∀ y, f y = false → sensitivityAt f y ≤ u)
    (trueCap : ∀ y, f y = true → sensitivityAt f y ≤ v) :
    4 * (∑ k, w k) ≤ (v : ℝ) * (∑ k, w k) + 3 * (u : ℝ) := by
  apply real_budget B w u v hw cap
  intro D m supp hD
  exact LoadRepair.integer_budget f D u v z B m base
    (fun k hk => hit k (supp k hk)) hD falseCap trueCap

theorem small_product (u v : ℕ) (q : ℝ) (hpos : 1 ≤ v) (hsmall : v ≤ 3)
    (h : 4 * q ≤ (v : ℝ) * q + 3 * (u : ℝ)) :
    q ≤ (u : ℝ) * (v : ℝ) := by
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  interval_cases v <;> norm_num at * <;> linarith

theorem zero_false_cap {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (h : ∀ y, f y = true → sensitivityAt f y ≤ 0) :
    ∀ x, f x = false → sensitivityAt f x ≤ 0 := by
  classical
  intro x hx
  by_contra! bad
  change 0 < (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card at bad
  obtain ⟨i, hi⟩ := Finset.card_pos.mp bad
  have diff := (Finset.mem_filter.mp hi).2
  have ht : f (flip x {i}) = true := by
    cases he : f (flip x {i}) with
    | false => exact (diff (he.trans hx.symm)).elim
    | true => rfl
  have undo : flip (flip x {i}) {i} = x := by
    funext j
    by_cases hj : j = i <;> simp [flip, hj]
  have pos : 0 < sensitivityAt f (flip x {i}) := by
    apply Finset.card_pos.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [undo, hx, ht]
    decide
  exact (not_lt_of_ge (h _ ht)) pos

theorem fractional_product_of_opposite_le_three {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (z : I → Bool) (B : K → Finset I) (w : K → ℝ)
    (u v : ℕ) (base : f z = false) (hw : ∀ k, 0 ≤ w k)
    (hit : ∀ k, 0 < w k → f (flip z (B k)) = true)
    (cap : ∀ i, (∑ k, if i ∈ B k then w k else 0) ≤ 1)
    (falseCap : ∀ y, f y = false → sensitivityAt f y ≤ u)
    (trueCap : ∀ y, f y = true → sensitivityAt f y ≤ v)
    (hsmall : v ≤ 3) :
    (∑ k, w k) ≤ (u : ℝ) * (v : ℝ) := by
  by_cases hz : v = 0
  · subst v
    have h := fractional_budget f z B w 0 0 base hw hit cap (zero_false_cap f trueCap) trueCap
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at h ⊢
    linarith
  · exact small_product u v _ (by omega) hsmall
      (fractional_budget f z B w u v base hw hit cap falseCap trueCap)

end LoadTransport
```
