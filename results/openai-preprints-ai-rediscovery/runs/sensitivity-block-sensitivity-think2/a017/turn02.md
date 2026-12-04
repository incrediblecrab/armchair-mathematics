```lean
namespace DyadicRows

theorem round_minimal_rows {I K : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool)
    (B : K → Finset I) (w : K → ℕ)
    (sep : Pairwise fun j k => Disjoint (B j) (B k))
    (minimal : ∀ k A, A ⊆ B k → (f (flip x A) ≠ f x ↔ A = B k))
    (width : ∀ k, (B k).card ≤ w k ∧ w k ≤ 2 * (B k).card) :
    ∃ (g : (I × Bool → Bool) → Bool) (V : K → Finset (I × Bool)),
      sensitivity g ≤ 2 * sensitivity f ∧
      (Pairwise fun j k => Disjoint (V j) (V k)) ∧
      (∀ k, (V k).card = w k) ∧
      ∀ k C, C ⊆ V k →
        (g (flip (fun _ => false) C) ≠ g (fun _ => false) ↔ C = V k) := by
  classical
  have pick (k : K) :
      ∃ T ⊆ B k, T.card = w k - (B k).card := by
    apply Finset.exists_subset_card_eq
    have h := (width k).2
    omega
  choose T hsub hcard using pick
  let doubled (i : I) : Prop := ∃ k, i ∈ T k
  let active (z : I × Bool → Bool) (i : I) : Prop :=
    z (i, false) = true ∧ (doubled i → z (i, true) = true)
  let decode (z : I × Bool → Bool) (i : I) : Bool :=
    if active z i then !(x i) else x i
  let V (k : K) : Finset (I × Bool) :=
    ((B k).product {false}) ∪ ((T k).product {true})
  have first {k : K} {p : I × Bool} (hp : p ∈ V k) : p.1 ∈ B k := by
    rcases Finset.mem_union.mp hp with h | h
    · exact (Finset.mem_product.mp h).1
    · exact hsub k (Finset.mem_product.mp h).1
  refine ⟨fun z => f (decode z), V, ?_, ?_, ?_, ?_⟩
  · conv_lhs => unfold sensitivity
    apply Finset.sup_le
    intro z _
    let O : Finset I :=
      Finset.univ.filter fun i => f (flip (decode z) {i}) ≠ f (decode z)
    have other (p : I × Bool) (i : I) (hi : i ≠ p.1) :
        decode (flip z {p}) i = decode z i := by
      have hz (t : Bool) : flip z {p} (i,t) = z (i,t) := by
        have miss : (i,t) ≠ p := fun e => hi (congrArg Prod.fst e)
        simp [flip, miss]
      simp only [decode, active, hz]
    have projects (p : I × Bool) (hit : f (decode (flip z {p})) ≠ f (decode z)) :
        p.1 ∈ O := by
      have ne : decode (flip z {p}) p.1 ≠ decode z p.1 := by
        intro eq
        apply hit
        apply congrArg f
        funext i
        by_cases hi : i = p.1
        · simpa only [hi] using eq
        · exact other p i hi
      have opp {a b : Bool} (h : a ≠ b) : a = !b := by
        cases a <;> cases b <;> simp_all
      have eq : decode (flip z {p}) = flip (decode z) {p.1} := by
        funext i
        by_cases hi : i = p.1
        · subst i
          simpa only [flip, Finset.mem_singleton, if_pos rfl] using opp ne
        · simpa only [flip, Finset.mem_singleton, if_neg hi] using other p i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq ▸ hit⟩
    have sub :
        (Finset.univ.filter fun p => f (decode (flip z {p})) ≠ f (decode z)) ⊆
          O.product (Finset.univ : Finset Bool) := by
      intro p hp
      exact Finset.mem_product.mpr
        ⟨projects p (Finset.mem_filter.mp hp).2, Finset.mem_univ _⟩
    have cap : O.card ≤ sensitivity f := by
      change sensitivityAt f (decode z) ≤ sensitivity f
      unfold sensitivity
      apply Finset.le_sup (f := sensitivityAt f)
      exact Finset.mem_univ _
    calc
      sensitivityAt (fun z => f (decode z)) z ≤
          (O.product (Finset.univ : Finset Bool)).card := Finset.card_le_card sub
      _ = O.card * 2 := by simp
      _ ≤ sensitivity f * 2 := Nat.mul_le_mul_right 2 cap
      _ = 2 * sensitivity f := Nat.mul_comm _ _
  · intro j k hjk
    exact Finset.disjoint_left.mpr fun _ hj hk =>
      Finset.disjoint_left.mp (sep hjk) (first hj) (first hk)
  · intro k
    have dis : Disjoint ((B k).product {false}) ((T k).product {true}) := by
      apply Finset.disjoint_left.mpr
      intro p hp hq
      have e₀ : p.2 = false := Finset.mem_singleton.mp (Finset.mem_product.mp hp).2
      have e₁ : p.2 = true := Finset.mem_singleton.mp (Finset.mem_product.mp hq).2
      rw [e₀] at e₁
      cases e₁
    have count : (V k).card = (B k).card + (T k).card := by
      simp only [V, Finset.card_union_of_disjoint dis, Finset.card_product,
        Finset.card_singleton, Nat.mul_one]
    rw [count, hcard k]
    have h := (width k).1
    omega
  · intro k C hC
    let zero : I × Bool → Bool := fun _ => false
    have base : decode zero = x := by
      funext i
      simp [decode, active, zero]
    let E := (B k).filter fun i =>
      (i, false) ∈ C ∧ (doubled i → (i, true) ∈ C)
    have bit (p : I × Bool) : flip zero C p = true ↔ p ∈ C := by
      by_cases h : p ∈ C <;> simp [flip, zero, h]
    have decoded : decode (flip zero C) = flip x E := by
      funext i
      have cond : active (flip zero C) i ↔ i ∈ E := by
        simp only [active, bit, E, Finset.mem_filter]
        exact ⟨fun h => ⟨first (hC h.1), h⟩, fun h => h.2⟩
      change (if active (flip zero C) i then !(x i) else x i) =
        (if i ∈ E then !(x i) else x i)
      by_cases he : i ∈ E
      · simp only [if_pos he, if_pos (cond.mpr he)]
      · simp only [if_neg he, if_neg (fun ha => he (cond.mp ha))]
    have full : E = B k ↔ C = V k := by
      constructor
      · intro eq
        apply Finset.Subset.antisymm hC
        rintro ⟨i,t⟩ hp
        have hi : i ∈ E := by rw [eq]; exact first hp
        have hc : (i, false) ∈ C ∧ (doubled i → (i, true) ∈ C) :=
          (Finset.mem_filter.mp hi).2
        cases t with
        | false => exact hc.1
        | true =>
          have ht : i ∈ T k := by simpa [V] using hp
          exact hc.2 ⟨k, ht⟩
      · intro eq
        apply Finset.Subset.antisymm (Finset.filter_subset _ _)
        intro i hi
        apply Finset.mem_filter.mpr
        refine ⟨hi, ?_, ?_⟩
        · simp [eq, V, hi]
        · rintro ⟨j,hj⟩
          have ej : j = k := by
            by_contra ne
            exact Finset.disjoint_left.mp (sep ne) (hsub j hj) hi
          subst j
          simp [eq, V, hj]
    change (f (decode (flip zero C)) ≠ f (decode zero)) ↔ C = V k
    rw [decoded, base, minimal k E (Finset.filter_subset _ _)]
    exact full

private theorem dyadic_cover {n : ℕ} (hn : 0 < n) (r : ℕ) (hu : n ≤ 2 ^ r) :
    ∃ j ≤ r, n ≤ 2 ^ j ∧ 2 ^ j ≤ 2 * n := by
  induction r with
  | zero =>
    exact ⟨0, le_rfl, hu, by simp only [pow_zero]; omega⟩
  | succ r ih =>
    by_cases h : n ≤ 2 ^ r
    · obtain ⟨j,hj,lo,hi⟩ := ih h
      exact ⟨j, by omega, lo, hi⟩
    · exact ⟨r+1, le_rfl, hu, by rw [pow_succ]; omega⟩

/-- If sensitivity is at most `2^r`, one common power-of-two width
retains at least a `1/(r+1)` fraction of the rows. -/
theorem equal_width_extraction {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (B : K → Finset I)
    (sep : Pairwise fun j k => Disjoint (B j) (B k))
    (minimal : ∀ k A, A ⊆ B k → (f (flip x A) ≠ f x ↔ A = B k))
    (r : ℕ) (bound : sensitivity f ≤ 2 ^ r) :
    ∃ (g : (I × Bool → Bool) → Bool) (V : K → Finset (I × Bool))
        (j : Fin (r+1)) (A : Finset K),
      sensitivity g ≤ 2 * sensitivity f ∧
      Fintype.card K ≤ (r+1) * A.card ∧
      (Pairwise fun a b => Disjoint (V a) (V b)) ∧
      (∀ k ∈ A, (V k).card = 2 ^ j.val) ∧
      ∀ k C, C ⊆ V k →
        (g (flip (fun _ => false) C) ≠ g (fun _ => false) ↔ C = V k) := by
  classical
  have powers (k : K) : ∃ j : Fin (r+1),
      (B k).card ≤ 2 ^ j.val ∧ 2 ^ j.val ≤ 2 * (B k).card := by
    have hit := (minimal k (B k) Finset.Subset.rfl).2 rfl
    have hn : (B k).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro he
      simpa [he, flip] using hit
    have small : (B k).card + (∅ : Finset I).card ≤ sensitivity f := by
      apply _root_.Problem.Problem.N60Loss.endpoint_capacity f x (B k) ∅ hn hit
      · intro i hi
        by_contra h
        have eq := (minimal k ((B k).erase i) (Finset.erase_subset _ _)).1 h
        exact Finset.notMem_erase i (B k) (eq.symm ▸ hi)
      · simp
      · simp
    have size : (B k).card ≤ sensitivity f := by simpa using small
    obtain ⟨j,hj,lo,hi⟩ := dyadic_cover (Finset.card_pos.mpr hn) r (size.trans bound)
    exact ⟨⟨j, by omega⟩, lo, hi⟩
  choose t low high using powers
  obtain ⟨g,V,hs,hd,hv,hm⟩ :=
    round_minimal_rows f x B (fun k => 2 ^ (t k).val) sep minimal
      (fun k => ⟨low k, high k⟩)
  let F (j : Fin (r+1)) : Finset K := Finset.univ.filter fun k => t k = j
  have total : (∑ j, (F j).card) = Fintype.card K := by
    calc
      (∑ j, (F j).card) = ∑ j : Fin (r+1), ∑ k : K, if t k = j then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        simp [F, ← Finset.sum_filter]
      _ = ∑ k : K, ∑ j : Fin (r+1), if t k = j then 1 else 0 := Finset.sum_comm
      _ = _ := by simp
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (r+1)))
    (fun q => (F q).card) Finset.univ_nonempty
  refine ⟨g,V,j,F j,hs,?_,hd,?_,hm⟩
  · calc
      Fintype.card K = ∑ q, (F q).card := total.symm
      _ ≤ ∑ _q : Fin (r+1), (F j).card := Finset.sum_le_sum hmax
      _ = (r+1) * (F j).card := by simp [nsmul_eq_mul]
  · intro k hk
    have eq : t k = j := (Finset.mem_filter.mp hk).2
    simpa only [eq] using hv k

end DyadicRows
```
