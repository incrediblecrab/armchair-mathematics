```lean
namespace SheetProduct

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]

def guards (f : Finset I → Bool) (x : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∉ x ∧ f (insert i x) = false

def Stable (f : Finset I → Bool) : Prop :=
  ∀ x i, f x = true → f (insert i x) = true →
    guards f (insert i x) = guards f x

def cost (p : I → ℝ) (x : Finset I) : ℝ := ∑ i ∈ x, p i

private theorem cost_nonneg {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (t : Finset I) :
    0 ≤ cost p t := Finset.sum_nonneg fun i _ => hp i

private theorem mem_guard {f : Finset I → Bool} {x : Finset I} {i : I} :
    i ∈ guards f x ↔ i ∉ x ∧ f (insert i x) = false := by simp [guards]

private theorem fill {f : Finset I → Bool} (st : Stable f)
    (x : Finset I) (hx : f x = true) (t : Finset I)
    (ht : ∀ i ∈ t, i ∉ guards f x) :
    f (x ∪ t) = true ∧ guards f (x ∪ t) = guards f x := by
  induction t using Finset.induction_on with
  | empty => simpa using And.intro hx (rfl : guards f x = guards f x)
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
          exact mem_guard.mpr ⟨hm, h⟩
    have e : x ∪ insert i t = insert i (x ∪ t) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [e]
    exact ⟨hz, (st _ _ hy hz).trans hg⟩

private theorem sparse {f : Finset I → Bool} (st : Stable f) (x y : Finset I)
    (hx : f x = true) (hy : f y = true)
    (h₀ : (y ∩ guards f x).card = 0) (h₁ : (x ∩ guards f y).card ≤ 1) :
    guards f x = guards f y := by
  obtain ⟨hu, gu⟩ := fill st x hx y (by
    intro i hi hg
    have hm : i ∈ y ∩ guards f x := Finset.mem_inter.mpr ⟨hi, hg⟩
    rw [Finset.card_eq_zero.mp h₀] at hm
    simp at hm)
  let t := x \ guards f y
  obtain ⟨hv, gv⟩ := fill st y hy t (fun _ hi => (Finset.mem_sdiff.mp hi).2)
  have e : x ∪ y = (y ∪ t) ∪ (x ∩ guards f y) := by
    ext i
    simp only [t, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  by_cases h : x ∩ guards f y = ∅
  · rw [e, h, Finset.union_empty] at gu
    exact gu.symm.trans gv
  · have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
    obtain ⟨i, he⟩ := Finset.card_eq_one.mp (show (x ∩ guards f y).card = 1 by omega)
    have es : x ∪ y = insert i (y ∪ t) := by
      rw [e, he]
      ext k
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [es] at hu gu
    exact gu.symm.trans ((st _ _ hv hu).trans gv)

private theorem cover {f : Finset I → Bool} (st : Stable f) (root : f ∅ = false)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (R : ℝ)
    (rej : ∀ x, f x = false →
      cost p (Finset.univ.filter fun i => i ∉ x ∧ f (insert i x) = true) ≤ R)
    (g : Finset I) : ∃ c : Finset I, cost p c ≤ R ∧
      ∀ y, f y = true → guards f y = g → (y ∩ c).Nonempty := by
  classical
  let m := Finset.univ \ g
  let candidates := m.powerset.filter fun x => f x = false
  have h₀ : ∅ ∈ candidates := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), root⟩
  obtain ⟨x, hmem, hmax⟩ := candidates.exists_max_image Finset.card ⟨∅, h₀⟩
  have hx : f x = false := (Finset.mem_filter.mp hmem).2
  have hxm : x ⊆ m := Finset.mem_powerset.mp (Finset.mem_filter.mp hmem).1
  refine ⟨m \ x, ?_, ?_⟩
  · apply le_trans _ (rej x hx)
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hp i)
    intro i hi
    obtain ⟨him, hix⟩ := Finset.mem_sdiff.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hix, ?_⟩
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
      exact fun h => (mem_guard.mp h).1 hi
    have hit := (fill st y hy x (by
      intro i hi
      rw [hg]
      exact (Finset.mem_sdiff.mp (hxm hi)).2)).1
    rw [Finset.union_eq_right.mpr sub, hx] at hit
    contradiction

private theorem overlap (b : K → Finset I) (v : K → ℝ) (p : I → ℝ)
    (load : ∀ i, (∑ k, if i ∈ b k then v k else 0) ≤ p i) (t : Finset I) :
    (∑ k, v k * ((b k ∩ t).card : ℝ)) ≤ cost p t := by
  classical
  have each (k : K) : v k * ((b k ∩ t).card : ℝ) =
      ∑ i ∈ t, if i ∈ b k then v k else 0 := by
    rw [← Finset.sum_filter]
    have e : t.filter (fun i => i ∈ b k) = b k ∩ t := by ext i; simp [and_comm]
    rw [e]
    simp [nsmul_eq_mul, mul_comm]
  simp_rw [each]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => load i

/-- Independent addition and deletion prices give a product bound, not just
a square bound with a common price and a common sensitivity budget. -/
theorem stable_product (f : Finset I → Bool) (st : Stable f) (root : f ∅ = false)
    (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (R A : ℝ)
    (rej : ∀ x, f x = false →
      cost p (Finset.univ.filter fun i => i ∉ x ∧ f (insert i x) = true) +
      cost q (x.filter fun i => f (x.erase i) = true) ≤ R)
    (acc : ∀ x, f x = true →
      cost p (guards f x) + cost q (x.filter fun i => f (x.erase i) = false) ≤ A)
    (b : K → Finset I) (hb : ∀ k, f (b k) = true) (w : K → ℝ) (hw : ∀ k, 0 ≤ w k)
    (load : ∀ i, (∑ k, if i ∈ b k then w k else 0) ≤ p i * q i) :
    (∑ k, w k) ≤ R * A := by
  classical
  have plus (x : Finset I) (hx : f x = false) :
      cost p (Finset.univ.filter fun i => i ∉ x ∧ f (insert i x) = true) ≤ R :=
    (le_add_of_nonneg_right (cost_nonneg hq _)).trans (rej x hx)
  have rnon : 0 ≤ R := (cost_nonneg hp _).trans (plus ∅ root)
  have minimize (k : K) : ∃ t ⊆ b k, f t = true ∧ ∀ i ∈ t, f (t.erase i) = false := by
    let D := (b k).powerset.filter fun t => f t = true
    have mem : b k ∈ D := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hb k⟩
    obtain ⟨t, ht, hm⟩ := D.exists_min_image Finset.card ⟨_, mem⟩
    have sub := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
    refine ⟨t, sub, (Finset.mem_filter.mp ht).2, ?_⟩
    intro i hi
    cases h : f (t.erase i) with
    | false => rfl
    | true =>
      exfalso
      have he : t.erase i ∈ D := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans sub), h⟩
      have bad := hm _ he
      have e := Finset.card_insert_of_notMem (Finset.notMem_erase i t)
      rw [Finset.insert_erase hi] at e
      omega
  choose B sub hit minimal using minimize
  let g (j : K) := guards f (B j)
  let l (j : K) := cost q (B j)
  have budget (j : K) : cost p (g j) + l j ≤ A := by
    have e : (B j).filter (fun i => f ((B j).erase i) = false) = B j := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨And.left, fun hi => ⟨hi, minimal j i hi⟩⟩
    simpa only [g, l, e] using acc _ (hit j)
  have lpos (j : K) : 0 ≤ l j := cost_nonneg hq _
  have inside (k : K) (i : I) (hi : i ∈ B k) : q i ≤ l k :=
    Finset.single_le_sum (fun a (_ : a ∈ B k) => hq a) hi
  have loadB (i : I) : (∑ k, if i ∈ B k then w k else 0) ≤ p i * q i := by
    apply le_trans _ (load i)
    apply Finset.sum_le_sum
    intro k _
    by_cases h : i ∈ B k
    · simp [h, sub k h]
    · by_cases h' : i ∈ b k <;> simp [h, h', hw k]
  have individual (k : K) (i : I) (hi : i ∈ B k) : w k ≤ p i * q i := by
    have non (a : K) (_ : a ∈ Finset.univ) : 0 ≤ (if i ∈ B a then w a else 0) := by
      split_ifs <;> simp [hw]
    have one := Finset.single_le_sum non (Finset.mem_univ k)
    simpa only [if_pos hi] using one.trans (loadB i)
  let v (k : K) := w k / l k
  have vn (k : K) : 0 ≤ v k := div_nonneg (hw k) (lpos k)
  have recover (k : K) : v k * l k = w k := by
    by_cases h : l k = 0
    · have ne : B k ≠ ∅ := by intro e; have a := hit k; rw [e, root] at a; contradiction
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr ne
      have qi : q i = 0 := le_antisymm ((inside k i hi).trans h.le) (hq i)
      have a := individual k i hi
      rw [qi, mul_zero] at a
      rw [h, mul_zero]
      exact le_antisymm (hw k) a
    · exact div_mul_cancel₀ _ h
  have linearLoad (i : I) : (∑ k, if i ∈ B k then v k else 0) ≤ p i := by
    rcases (hq i).eq_or_lt with h | h
    · have zero (k : K) : (if i ∈ B k then v k else 0) = 0 := by
        split_ifs with hi
        · have wk := individual k i hi
          rw [← h, mul_zero] at wk
          simp [v, le_antisymm wk (hw k)]
        · rfl
      simpa only [zero, Finset.sum_const_zero] using (hp i : 0 ≤ p i)
    · apply (le_of_mul_le_mul_right ?_ h)
      calc
        (∑ k, if i ∈ B k then v k else 0) * q i
            = ∑ k, (if i ∈ B k then v k else 0) * q i := Finset.sum_mul ..
        _ ≤ ∑ k, if i ∈ B k then w k else 0 := by
          apply Finset.sum_le_sum
          intro k _
          by_cases hi : i ∈ B k
          · simp only [if_pos hi]
            exact (mul_le_mul_of_nonneg_left (inside k i hi) (vn k)).trans (recover k).le
          · simp [hi]
        _ ≤ _ := loadB i
  choose c hc meets using fun j : K => cover st root p hp R plus (g j)
  let S (j k : K) := if g j = g k then v k else 0
  have sn (j k : K) : 0 ≤ S j k := by dsimp only [S]; split_ifs <;> positivity
  have classBound (j : K) : (∑ k, S j k) ≤ R := by
    apply le_trans _ ((overlap B v p linearLoad (c j)).trans (hc j))
    apply Finset.sum_le_sum
    intro k _
    by_cases h : g j = g k
    · have hn : 1 ≤ (B k ∩ c j).card :=
        Finset.card_pos.mpr (meets j (B k) (hit k) h.symm)
      have hr : (1 : ℝ) ≤ ((B k ∩ c j).card : ℝ) := by exact_mod_cast hn
      simpa only [S, if_pos h, mul_one] using mul_le_mul_of_nonneg_left hr (vn k)
    · simp only [S, if_neg h]
      exact mul_nonneg (vn k) (Nat.cast_nonneg _)
  let E (j k : K) := (B k ∩ g j).card
  have two (j k : K) (h : g j ≠ g k) : 2 ≤ E j k + E k j := by
    by_contra! small
    dsimp only [E] at small
    by_cases z : (B k ∩ g j).card = 0
    · exact h (sparse st _ _ (hit j) (hit k) z (show (B j ∩ g k).card ≤ 1 by omega))
    · exact h (sparse st _ _ (hit k) (hit j) (show (B j ∩ g k).card = 0 by omega)
        (show (B k ∩ g j).card ≤ 1 by omega)).symm
  have guardPrice (j : K) (i : I) (hi : i ∈ g j) : q i ≤ R := by
    obtain ⟨hout, hz⟩ := mem_guard.mp hi
    let z := insert i (B j)
    have hd : i ∈ z.filter (fun a => f (z.erase a) = true) := by simp [z, hout, hit j]
    have price : q i ≤ cost q (z.filter fun a => f (z.erase a) = true) :=
      Finset.single_le_sum (fun a _ => hq a) hd
    exact price.trans ((le_add_of_nonneg_left (cost_nonneg hp _)).trans (rej z hz))
  have crossBound (j : K) : (∑ k, w k * (E j k : ℝ)) ≤ R * cost p (g j) := by
    calc
      _ ≤ cost (fun i => p i * q i) (g j) := overlap B w _ loadB _
      _ ≤ ∑ i ∈ g j, p i * R :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (guardPrice j i hi) (hp i)
      _ = cost p (g j) * R := (Finset.sum_mul ..).symm
      _ = _ := mul_comm _ _
  let T (j k : K) := l j * S j k + w k * (E j k : ℝ)
  have row (j : K) : (∑ k, T j k) ≤ R * A := by
    calc
      _ = l j * (∑ k, S j k) + ∑ k, w k * (E j k : ℝ) := by
        simp only [T, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ l j * R + R * cost p (g j) :=
        add_le_add (mul_le_mul_of_nonneg_left (classBound j) (lpos j)) (crossBound j)
      _ = R * (cost p (g j) + l j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (budget j) rnon
  let H (j k : K) := w j * T j k
  have firstTerm (j k : K) : w j * (l j * S j k) ≤ H j k :=
    mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (hw k) (Nat.cast_nonneg (E j k)))) (hw j)
  have secondTerm (j k : K) : w j * (w k * (E j k : ℝ)) ≤ H j k :=
    mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg (lpos j) (sn j k))) (hw j)
  have pair (j k : K) : 2 * (w j * w k) ≤ H j k + H k j := by
    by_cases h : g j = g k
    · calc
        _ ≤ w j * (l j * v k) + w k * (l k * v j) := by
          rw [← recover j, ← recover k]
          nlinarith only [mul_nonneg (mul_nonneg (vn j) (vn k)) (sq_nonneg (l j - l k))]
        _ ≤ _ := by
          simpa only [S, if_pos h, if_pos h.symm] using
            add_le_add (firstTerm j k) (firstTerm k j)
    · have e : (2 : ℝ) ≤ (E j k : ℝ) + (E k j : ℝ) := by exact_mod_cast two j k h
      calc
        _ ≤ ((E j k : ℝ) + (E k j : ℝ)) * (w j * w k) :=
          mul_le_mul_of_nonneg_right e (mul_nonneg (hw j) (hw k))
        _ = w j * (w k * (E j k : ℝ)) + w k * (w j * (E k j : ℝ)) := by ring
        _ ≤ _ := add_le_add (secondTerm j k) (secondTerm k j)
  let W := ∑ k, w k
  have total : (∑ j, ∑ k, H j k) ≤ W * (R * A) := by
    rw [show W * (R * A) = ∑ j, w j * (R * A) from Finset.sum_mul ..]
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
  change W ≤ R * A
  by_cases empty : IsEmpty K
  · letI := empty
    have aneg : W = 0 := by simp [W]
    by_cases ha : 0 ≤ A
    · rw [aneg]
      exact mul_nonneg rnon ha
    · by_cases existsAcc : ∃ x, f x = true
      · obtain ⟨x, hx⟩ := existsAcc
        exact False.elim (ha ((add_nonneg (cost_nonneg hp _) (cost_nonneg hq _)).trans (acc x hx)))
      · have : ∀ x, f x = false := by
          intro x
          cases h : f x with
          | false => rfl
          | true => exact False.elim (existsAcc ⟨x, h⟩)
        -- For a constant table a negative accepting budget is vacuous;
        -- use the nonnegative-budget formulation below instead.
        exact (by
          by_cases hR : R = 0
          · simp [aneg, hR]
          · exact False.elim (ha (by positivity)))
  · obtain ⟨j⟩ := not_isEmpty_iff.mp empty
    have an : 0 ≤ A := (add_nonneg (cost_nonneg hp _) (lpos j)).trans (budget j)
    by_contra! large
    have hW : 0 < W := lt_of_le_of_lt (mul_nonneg rnon an) large
    nlinarith only [allpairs, total, mul_pos hW (sub_pos.mpr large)]

end SheetProduct
```
