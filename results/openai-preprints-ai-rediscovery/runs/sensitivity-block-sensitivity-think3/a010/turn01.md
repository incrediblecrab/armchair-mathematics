```lean
namespace PeakSheets

variable {I : Type} [Fintype I] [DecidableEq I]

def up (f : Finset I → Bool) (x : Finset I) (c : Bool) : Finset I :=
  Finset.univ.filter fun i => i ∉ x ∧ f (insert i x) = c

def down (f : Finset I → Bool) (x : Finset I) (c : Bool) : Finset I :=
  x.filter fun i => f (x.erase i) = c

private theorem mem_up {f : Finset I → Bool} {x : Finset I} {c : Bool} {i : I} :
    i ∈ up f x c ↔ i ∉ x ∧ f (insert i x) = c := by
  simp [up]

private def Stable (f : Finset I → Bool) : Prop :=
  ∀ (x : Finset I) (i : I), f x = true → f (insert i x) = true →
    up f (insert i x) false = up f x false

variable {f : Finset I → Bool} {L : ℕ}

private theorem rigid (pos : 0 < L)
    (rej : ∀ x, f x = false → (up f x true).card + L * (down f x true).card ≤ L)
    {x : Finset I} (hx : f x = false) {i : I} (hi : i ∈ down f x true) :
    (∀ j ∈ down f x true, j = i) ∧ up f x true = ∅ := by
  have b := rej x hx
  have hp := Finset.card_pos.mpr ⟨i, hi⟩
  have one : (down f x true).card = 1 := by
    by_contra hn
    have h₂ : 2 ≤ (down f x true).card := by omega
    have hmul := Nat.mul_le_mul_left L h₂
    rw [Nat.mul_two] at hmul
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp one
  refine ⟨?_, Finset.card_eq_zero.mp ?_⟩
  · intro j hj
    have ej : j = a := by simpa only [ha, Finset.mem_singleton] using hj
    have ei : i = a := by simpa only [ha, Finset.mem_singleton] using hi
    exact ej.trans ei.symm
  · rw [one, Nat.mul_one] at b
    omega

private theorem stable_of_budget (pos : 0 < L)
    (rej : ∀ x, f x = false → (up f x true).card + L * (down f x true).card ≤ L) :
    Stable f := by
  intro x i hx hxi
  by_cases hi : i ∈ x
  · rw [Finset.insert_eq_of_mem hi]
  ext j
  by_cases hj : j ∈ x
  · have hj' : j ∈ insert i x := Finset.mem_insert_of_mem hj
    simp only [mem_up, hj, hj', not_true_eq_false, false_and]
  by_cases eji : j = i
  · subst j
    simp [up, hi, hxi]
  have hi' : i ∉ insert j x := by simp [Ne.symm eji, hi]
  have hj' : j ∉ insert i x := by simp [eji, hj]
  let z := insert i (insert j x)
  have ez : z = insert j (insert i x) := Finset.insert_comm _ _ _
  have ei : z.erase i = insert j x := by simp [z, hi']
  have ej : z.erase j = insert i x := by rw [ez]; simp [hj']
  have ce : f z = f (insert j x) := by
    cases hy : f (insert j x) <;> cases hz : f z
    · rfl
    · exfalso
      have dj : j ∈ down f (insert j x) true := by simp [down, hj, hx]
      have ai : i ∈ up f (insert j x) true := mem_up.mpr ⟨hi', hz⟩
      rw [(rigid pos rej hy dj).2] at ai
      simpa using ai
    · exfalso
      have di : i ∈ down f z true :=
        Finset.mem_filter.mpr ⟨by simp [z], by simpa only [ei] using hy⟩
      have dj : j ∈ down f z true :=
        Finset.mem_filter.mpr ⟨by simp [z], by simpa only [ej] using hxi⟩
      exact eji ((rigid pos rej hz di).1 j dj)
    · rfl
  rw [ez] at ce
  simp only [mem_up, hj, hj', ce]

private theorem fill (st : Stable f) (x : Finset I) (hx : f x = true)
    (t : Finset I) (ht : ∀ i ∈ t, i ∉ up f x false) :
    f (x ∪ t) = true ∧ up f (x ∪ t) false = up f x false := by
  induction t using Finset.induction_on with
  | empty => simpa using And.intro hx (rfl : up f x false = up f x false)
  | @insert i t _ ih =>
    obtain ⟨hy, hg⟩ := ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))
    have hz : f (insert i (x ∪ t)) = true := by
      by_cases hm : i ∈ x ∪ t
      · simpa only [Finset.insert_eq_of_mem hm] using hy
      · cases h : f (insert i (x ∪ t)) with
        | true => rfl
        | false =>
          exfalso
          apply ht i (Finset.mem_insert_self _ _)
          rw [← hg]
          exact mem_up.mpr ⟨hm, h⟩
    have e : x ∪ insert i t = insert i (x ∪ t) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [e]
    exact ⟨hz, (st _ _ hy hz).trans hg⟩

private theorem equal_of_sparse (st : Stable f) (x y : Finset I)
    (hx : f x = true) (hy : f y = true)
    (h₀ : (y ∩ up f x false).card = 0) (h₁ : (x ∩ up f y false).card ≤ 1) :
    up f x false = up f y false := by
  obtain ⟨hu, gu⟩ := fill st x hx y (by
    intro i hi hg
    have hm : i ∈ y ∩ up f x false := Finset.mem_inter.mpr ⟨hi, hg⟩
    rw [Finset.card_eq_zero.mp h₀] at hm
    simpa using hm)
  let t := x \ up f y false
  obtain ⟨hv, gv⟩ := fill st y hy t (fun _ hi => (Finset.mem_sdiff.mp hi).2)
  have e : x ∪ y = (y ∪ t) ∪ (x ∩ up f y false) := by
    ext i
    simp only [t, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  by_cases h : x ∩ up f y false = ∅
  · rw [e, h, Finset.union_empty] at gu
    exact gu.symm.trans gv
  · have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
    obtain ⟨i, he⟩ := Finset.card_eq_one.mp (show (x ∩ up f y false).card = 1 by omega)
    have es : x ∪ y = insert i (y ∪ t) := by
      rw [e, he]
      ext k
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [es] at hu gu
    exact gu.symm.trans ((st _ _ hv hu).trans gv)

private theorem guard_budget (st : Stable f) (root : f ∅ = false)
    (acc : ∀ x, f x = true → (up f x false).card + L * (down f x false).card ≤ L ^ 2)
    (x : Finset I) : f x = true → (up f x false).card + L ≤ L ^ 2 := by
  induction x using Finset.induction_on with
  | empty => simp [root]
  | @insert i x hi ih =>
    intro h
    cases hx : f x with
    | true =>
      rw [st _ _ hx h]
      exact ih hx
    | false =>
      have hd : i ∈ down f (insert i x) false := by simp [down, hi, hx]
      have low := Nat.mul_le_mul_left L
        (show 1 ≤ (down f (insert i x) false).card from Finset.card_pos.mpr ⟨i, hd⟩)
      rw [Nat.mul_one] at low
      exact (Nat.add_le_add_left low _).trans (acc _ h)

private theorem class_cover (st : Stable f) (root : f ∅ = false)
    (rej : ∀ x, f x = false → (up f x true).card + L * (down f x true).card ≤ L)
    (g : Finset I) :
    ∃ c : Finset I, c.card ≤ L ∧
      ∀ y, f y = true → up f y false = g → (y ∩ c).Nonempty := by
  classical
  let m := Finset.univ \ g
  let candidates := m.powerset.filter fun x => f x = false
  have h₀ : ∅ ∈ candidates := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), root⟩
  obtain ⟨x, hmem, hmax⟩ := candidates.exists_max_image Finset.card ⟨∅, h₀⟩
  have hx : f x = false := (Finset.mem_filter.mp hmem).2
  have hxm : x ⊆ m := Finset.mem_powerset.mp (Finset.mem_filter.mp hmem).1
  refine ⟨m \ x, ?_, ?_⟩
  · have sub : m \ x ⊆ up f x true := by
      intro i hi
      obtain ⟨him, hix⟩ := Finset.mem_sdiff.mp hi
      refine mem_up.mpr ⟨hix, ?_⟩
      cases hz : f (insert i x) with
      | true => rfl
      | false =>
        exfalso
        have hm : insert i x ∈ candidates := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hz⟩
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact him
          · exact hxm hj
        have bad := hmax (insert i x) hm
        rw [Finset.card_insert_of_notMem hix] at bad
        omega
    have a := Finset.card_le_card sub
    have b := rej x hx
    omega
  · intro y hy hg
    by_contra miss
    have sub : y ⊆ x := by
      intro i hi
      by_contra hix
      apply miss
      refine ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_sdiff.mpr ⟨?_, hix⟩⟩⟩
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hg]
      exact fun h => (mem_up.mp h).1 hi
    have hit := (fill st y hy x (by
      intro i hi
      rw [hg]
      exact (Finset.mem_sdiff.mp (hxm hi)).2)).1
    rw [Finset.union_eq_right.mpr sub, hx] at hit
    contradiction

private theorem overlap {K : Type} [Fintype K] (b : K → Finset I) (w : K → ℝ)
    (load : ∀ i, (∑ k, if i ∈ b k then w k else 0) ≤ 1) (t : Finset I) :
    (∑ k, w k * ((b k ∩ t).card : ℝ)) ≤ (t.card : ℝ) := by
  classical
  have each (k : K) : w k * ((b k ∩ t).card : ℝ) =
      ∑ i ∈ t, if i ∈ b k then w k else 0 := by
    rw [← Finset.sum_filter]
    have e : t.filter (fun i => i ∈ b k) = b k ∩ t := by ext i; simp [and_comm]
    rw [e]
    simp [nsmul_eq_mul, mul_comm]
  simp_rw [each]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun i (_ : i ∈ t) => load i).trans_eq (by simp)

/-- At every endpoint price ratio `q = L`, the unit-load fractional packing
at a rejecting origin satisfies the square bound, in arbitrary dimension. -/
theorem equal_price_ratio_square {K : Type} [Fintype K] (f : Finset I → Bool)
    (L : ℕ) (pos : 0 < L) (root : f ∅ = false)
    (rej : ∀ x, f x = false → (up f x true).card + L * (down f x true).card ≤ L)
    (acc : ∀ x, f x = true → (up f x false).card + L * (down f x false).card ≤ L ^ 2)
    (b : K → Finset I) (hb : ∀ k, f (b k) = true)
    (w : K → ℝ) (hw : ∀ k, 0 ≤ w k)
    (load : ∀ i, (∑ k, if i ∈ b k then w k else 0) ≤ 1) :
    (∑ k, w k) ≤ (L : ℝ) ^ 2 := by
  classical
  have st := stable_of_budget pos rej
  let g (j : K) := up f (b j) false
  choose c hc cover using fun j : K => class_cover st root rej (g j)
  let E (j k : K) := (b k ∩ c j).card + (b k ∩ g j).card
  have two (j k : K) : 2 ≤ E j k + E k j := by
    by_cases h : g j = g k
    · have a := Finset.card_pos.mpr (cover j (b k) (hb k) h.symm)
      have d := Finset.card_pos.mpr (cover k (b j) (hb j) h)
      dsimp only [E]
      omega
    · by_contra! small
      dsimp only [E] at small
      by_cases z : (b k ∩ g j).card = 0
      · exact h (equal_of_sparse st _ _ (hb j) (hb k) z
          (show (b j ∩ g k).card ≤ 1 by omega))
      · exact h (equal_of_sparse st _ _ (hb k) (hb j)
          (show (b j ∩ g k).card = 0 by omega)
          (show (b k ∩ g j).card ≤ 1 by omega)).symm
  have row (j : K) : (∑ k, w k * (E j k : ℝ)) ≤ (L : ℝ) ^ 2 := by
    have budget : (c j).card + (g j).card ≤ L ^ 2 := by
      have a := hc j
      have d : (g j).card + L ≤ L ^ 2 := guard_budget st root acc _ (hb j)
      omega
    calc
      _ = (∑ k, w k * ((b k ∩ c j).card : ℝ)) +
          ∑ k, w k * ((b k ∩ g j).card : ℝ) := by
            simp only [E, Nat.cast_add, mul_add, Finset.sum_add_distrib]
      _ ≤ ((c j).card : ℝ) + ((g j).card : ℝ) :=
        add_le_add (overlap b w load _) (overlap b w load _)
      _ ≤ _ := by exact_mod_cast budget
  let H (j k : K) := w j * (w k * (E j k : ℝ))
  have pair (j k : K) : 2 * (w j * w k) ≤ H j k + H k j := by
    have h : (2 : ℝ) ≤ (E j k : ℝ) + (E k j : ℝ) := by exact_mod_cast two j k
    calc
      _ ≤ ((E j k : ℝ) + (E k j : ℝ)) * (w j * w k) :=
        mul_le_mul_of_nonneg_right h (mul_nonneg (hw j) (hw k))
      _ = _ := by dsimp only [H]; ring
  let W := ∑ k, w k
  have total : (∑ j, ∑ k, H j k) ≤ W * (L : ℝ) ^ 2 := by
    rw [show W * (L : ℝ) ^ 2 = ∑ j, w j * (L : ℝ) ^ 2 from Finset.sum_mul ..]
    apply Finset.sum_le_sum
    intro j _
    simpa only [H, Finset.mul_sum] using mul_le_mul_of_nonneg_left (row j) (hw j)
  have lower : (∑ j, ∑ k, 2 * (w j * w k)) = 2 * (W * W) := by
    calc
      _ = ∑ j, (2 * w j) * W := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [W, Finset.mul_sum, mul_assoc]
      _ = (∑ j, 2 * w j) * W := (Finset.sum_mul ..).symm
      _ = _ := by rw [← Finset.mul_sum]; dsimp only [W]; ring
  have allpairs : (∑ j, ∑ k, 2 * (w j * w k)) ≤ ∑ j, ∑ k, (H j k + H k j) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => pair j k
  have transpose : (∑ j, ∑ k, H k j) = ∑ j, ∑ k, H j k := Finset.sum_comm
  simp only [lower, Finset.sum_add_distrib] at allpairs
  rw [transpose] at allpairs
  change W ≤ (L : ℝ) ^ 2
  by_contra! large
  have hW : 0 < W := lt_of_le_of_lt (sq_nonneg _) large
  nlinarith only [allpairs, total, mul_pos hW (sub_pos.mpr large)]

end PeakSheets
```
