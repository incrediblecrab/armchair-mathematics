```lean
namespace ThreeHalvesSearch

def adds {n : ℕ} (g : Finset (Fin n) → Bool) (X : Finset (Fin n)) :=
  Finset.univ.filter fun i => i ∉ X ∧ g (insert i X) ≠ g X

def dels {n : ℕ} (g : Finset (Fin n) → Bool) (X : Finset (Fin n)) :=
  X.filter fun i => g (X.erase i) ≠ g X

/-- The weighted sensitivity budget `(L,q) = (3,3/2)`, scaled by two. -/
def Budget {n : ℕ} (g : Finset (Fin n) → Bool) : Prop :=
  ∀ X, 2 * (adds g X).card + 3 * (dels g X).card ≤
    if g X = true then 9 else 6

def outside {n : ℕ} (A : Finset (Fin n)) : Finset (Fin n) := Finset.univ \ A

def swaps {n : ℕ} (g : Finset (Fin n) → Bool) (A : Finset (Fin n)) (a : Fin n) :=
  (outside A).filter fun i => g (insert i (A.erase a)) = true

private theorem card_count {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, (if p x then 1 else 0 : ℕ) := by
  calc
    _ = ∑ _x ∈ s.filter p, (1 : ℕ) := by simp
    _ = _ := by rw [Finset.sum_filter]

/-- Covering the rejecting double extensions suffices when all single extensions accept. -/
theorem double_extension_certificate {n : ℕ} (g : Finset (Fin n) → Bool)
    (hb : Budget g) (A K : Finset (Fin n)) (hA : g A = true)
    (hone : ∀ i, i ∉ A → g (insert i A) = true)
    (hpair : ∀ i j, i ∉ A → j ∉ A → i ≠ j →
      g (insert j (insert i A)) = false → i ∈ K ∨ j ∈ K) :
    ∀ X, A ⊆ X → Disjoint X K → g X = true := by
  classical
  intro X
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    intro hAX hd
    by_contra hx
    have hz : g X = false := by cases he : g X <;> simp_all
    have hsub : X \ A ⊆ dels g X := by
      intro i hi
      obtain ⟨hiX, hiA⟩ := Finset.mem_sdiff.mp hi
      have hAX' : A ⊆ X.erase i := by
        intro a ha
        exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hiA ha, hAX ha⟩
      have hd' : Disjoint (X.erase i) K := by
        apply Finset.disjoint_left.mpr
        intro a ha hk
        exact (Finset.disjoint_left.mp hd) (Finset.mem_of_mem_erase ha) hk
      have he := ih (X.erase i) (Finset.erase_ssubset hiX) hAX' hd'
      exact Finset.mem_filter.mpr ⟨hiX, by simp [he, hz]⟩
    have hcard := Finset.card_le_card hsub
    have hbudget : 2 * (adds g X).card + 3 * (dels g X).card ≤ 6 := by
      simpa [hz] using hb X
    have hu : (X \ A) ∪ A = X := by
      ext v
      simp only [Finset.mem_union, Finset.mem_sdiff]
      by_cases hv : v ∈ A
      · simp [hv, hAX hv]
      · simp [hv]
    have hc : (X \ A).card = 0 ∨ (X \ A).card = 1 ∨ (X \ A).card = 2 := by omega
    rcases hc with hc | hc | hc
    · have he : A = X := by simpa [Finset.card_eq_zero.mp hc] using hu
      exact hx (he ▸ hA)
    · obtain ⟨i, ei⟩ := Finset.card_eq_one.mp hc
      have hi : i ∈ X \ A := by simp [ei]
      have he : insert i A = X := by simpa [ei] using hu
      exact hx (he ▸ hone i (Finset.mem_sdiff.mp hi).2)
    · obtain ⟨i, j, hij, eij⟩ := Finset.card_eq_two.mp hc
      have hi : i ∈ X \ A := by simp [eij]
      have hj : j ∈ X \ A := by simp [eij]
      have he : insert j (insert i A) = X := by
        calc
          _ = (X \ A) ∪ A := by ext v; simp [eij, or_assoc, or_comm, or_left_comm]
          _ = X := hu
      obtain h | h := hpair i j (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).2
        hij (by simpa only [he] using hz)
      · exact (Finset.disjoint_left.mp hd) (Finset.mem_sdiff.mp hi).1 h
      · exact (Finset.disjoint_left.mp hd) (Finset.mem_sdiff.mp hj).1 h

theorem swap_budget {n : ℕ} (g : Finset (Fin n) → Bool) (hb : Budget g)
    (A : Finset (Fin n)) (hA : g A = true) (a : Fin n) (ha : a ∈ A)
    (hp : g (A.erase a) = false) : (swaps g A a).card ≤ 2 := by
  classical
  have hs : insert a (swaps g A a) ⊆ adds g (A.erase a) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp,
        by simp [Finset.insert_erase ha, hA, hp]⟩
    · obtain ⟨hi', hg⟩ := Finset.mem_filter.mp hi
      have hiA : i ∉ A := by simpa [outside] using hi'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => hiA (Finset.mem_of_mem_erase h), by simp [hg, hp]⟩
  have hn : a ∉ swaps g A a := by simp [swaps, outside, ha]
  have hc : (swaps g A a).card + 1 ≤ (adds g (A.erase a)).card := by
    simpa [hn] using Finset.card_le_card hs
  have hb' : 2 * (adds g (A.erase a)).card + 3 * (dels g (A.erase a)).card ≤ 6 := by
    simpa [hp] using hb (A.erase a)
  omega

/-- At the two-deletion threshold, any accepting triple with rejecting predecessors
has an accepting certificate using at most three negative coordinates. Each negative
coordinate costs two accepting single-coordinate replacements of the triple. -/
theorem triple_swap_certificate {n : ℕ} (g : Finset (Fin n) → Bool) (hb : Budget g)
    (A : Finset (Fin n)) (hsize : A.card = 3) (hA : g A = true)
    (hpred : ∀ a ∈ A, g (A.erase a) = false) :
    ∃ K : Finset (Fin n), Disjoint A K ∧ K.card ≤ 3 ∧
      2 * K.card ≤ ∑ a ∈ A, (swaps g A a).card ∧
      ∀ X, A ⊆ X → Disjoint X K → g X = true := by
  classical
  have hd : A ⊆ dels g A := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨ha, by simp [hpred a ha, hA]⟩
  have hdcard := Finset.card_le_card hd
  have hbA : 2 * (adds g A).card + 3 * (dels g A).card ≤ 9 := by
    simpa [hA] using hb A
  have hone (i : Fin n) (hi : i ∉ A) : g (insert i A) = true := by
    by_contra hn
    have hm : i ∈ adds g A := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hi, by simpa [hA] using hn⟩
    have hc := Finset.card_pos.mpr ⟨i, hm⟩
    omega
  let N (i : Fin n) := adds g (insert i A)
  let lo (i : Fin n) : Prop := ∃ j ∈ N i, i < j
  let up (i : Fin n) : Prop := ∃ j ∈ N i, j < i
  let L := (outside A).filter lo
  let R := (outside A).filter up
  -- A vertex used by both ordered covers has two distinct rejecting neighbors.
  -- This requires at least two deletions of the original triple to stop being sensitive.
  have localCharge (i : Fin n) (hi : i ∈ outside A) :
      (if lo i then 1 else 0 : ℕ) + (if up i then 1 else 0) ≤
        ∑ a ∈ A, (if g (insert i (A.erase a)) = true then 1 else 0 : ℕ) := by
    have hiA : i ∉ A := by simpa [outside] using hi
    let T := A.filter fun a => g (insert i (A.erase a)) = true
    have hT : T ⊆ A := Finset.filter_subset _ _
    have hs : A \ T ⊆ dels g (insert i A) := by
      intro a ha
      obtain ⟨haA, han⟩ := Finset.mem_sdiff.mp ha
      have hai : a ≠ i := by rintro rfl; exact hiA haA
      have he : (insert i A).erase a = insert i (A.erase a) := by
        ext v
        simp only [Finset.mem_erase, Finset.mem_insert]
        grind
      refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem haA, ?_⟩
      rw [he, hone i hiA]
      exact fun h => han (Finset.mem_filter.mpr ⟨haA, h⟩)
    have hc := Finset.card_le_card hs
    rw [Finset.card_sdiff_of_subset hT, hsize] at hc
    have hb' : 2 * (N i).card + 3 * (dels g (insert i A)).card ≤ 9 := by
      simpa [N, hone i hiA] using hb (insert i A)
    have hdeg : (if lo i then 1 else 0 : ℕ) + (if up i then 1 else 0) ≤
        (N i).card := by
      by_cases hl : lo i <;> by_cases hr : up i
      · obtain ⟨j, hj, hij⟩ := hl
        obtain ⟨k, hk, hki⟩ := hr
        have hne : j ≠ k := ne_of_gt (lt_trans hki hij)
        have htwo : 1 < (N i).card := Finset.one_lt_card.mpr ⟨j, hj, k, hk, hne⟩
        have hl' : lo i := ⟨j, hj, hij⟩
        have hr' : up i := ⟨k, hk, hki⟩
        simp [hl', hr']; omega
      · obtain ⟨j, hj, hij⟩ := hl
        have hl' : lo i := ⟨j, hj, hij⟩
        have hp : 0 < (N i).card := Finset.card_pos.mpr ⟨j, hj⟩
        simpa [hl', hr] using hp
      · obtain ⟨j, hj, hji⟩ := hr
        have hr' : up i := ⟨j, hj, hji⟩
        have hp : 0 < (N i).card := Finset.card_pos.mpr ⟨j, hj⟩
        simpa [hl, hr'] using hp
      · simp [hl, hr]
    have ht : (if lo i then 1 else 0 : ℕ) + (if up i then 1 else 0) ≤ 2 := by
      split_ifs <;> decide
    have hcharge : (if lo i then 1 else 0 : ℕ) + (if up i then 1 else 0) ≤ T.card := by
      omega
    simpa only [T, card_count] using hcharge
  have total : L.card + R.card ≤ ∑ a ∈ A, (swaps g A a).card := calc
    _ = ∑ i ∈ outside A, ((if lo i then 1 else 0 : ℕ) + (if up i then 1 else 0)) := by
      simp only [L, R, card_count, Finset.sum_add_distrib]
    _ ≤ ∑ i ∈ outside A, ∑ a ∈ A,
        (if g (insert i (A.erase a)) = true then 1 else 0 : ℕ) :=
      Finset.sum_le_sum localCharge
    _ = ∑ a ∈ A, ∑ i ∈ outside A,
        (if g (insert i (A.erase a)) = true then 1 else 0 : ℕ) := Finset.sum_comm
    _ = _ := by simp only [swaps, card_count]
  have six : ∑ a ∈ A, (swaps g A a).card ≤ 6 := calc
    _ ≤ ∑ _a ∈ A, (2 : ℕ) := Finset.sum_le_sum fun a ha =>
      swap_budget g hb A hA a ha (hpred a ha)
    _ = 6 := by simp [hsize]
  have both (i j : Fin n) (hia : i ∉ A) (hja : j ∉ A) (hij : i ≠ j)
      (hz : g (insert j (insert i A)) = false) :
      (i ∈ L ∨ j ∈ L) ∧ (i ∈ R ∨ j ∈ R) := by
    have hz' : g (insert i (insert j A)) = false := by
      simpa only [Finset.insert_comm j i A] using hz
    have hjN : j ∈ N i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simp [Ne.symm hij, hja], by simp [hz, hone i hia]⟩
    have hiN : i ∈ N j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simp [hij, hia], by simp [hz', hone j hja]⟩
    have hiV : i ∈ outside A := by simpa [outside] using hia
    have hjV : j ∈ outside A := by simpa [outside] using hja
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨Or.inl (Finset.mem_filter.mpr ⟨hiV, j, hjN, h⟩),
        Or.inr (Finset.mem_filter.mpr ⟨hjV, i, hiN, h⟩)⟩
    · exact ⟨Or.inr (Finset.mem_filter.mpr ⟨hjV, i, hiN, h⟩),
        Or.inl (Finset.mem_filter.mpr ⟨hiV, j, hjN, h⟩)⟩
  obtain ⟨K, hKV, hcost, hpair⟩ :
      ∃ K : Finset (Fin n), K ⊆ outside A ∧
        2 * K.card ≤ ∑ a ∈ A, (swaps g A a).card ∧
        ∀ i j, i ∉ A → j ∉ A → i ≠ j → g (insert j (insert i A)) = false →
          i ∈ K ∨ j ∈ K := by
    by_cases h : L.card ≤ R.card
    · exact ⟨L, Finset.filter_subset _ _, by omega,
        fun i j hi hj hn hz => (both i j hi hj hn hz).1⟩
    · exact ⟨R, Finset.filter_subset _ _, by omega,
        fun i j hi hj hn hz => (both i j hi hj hn hz).2⟩
  refine ⟨K, Finset.disjoint_left.mpr ?_, by omega, hcost,
    double_extension_certificate g hb A K hA hone hpair⟩
  intro i hi hk
  have hn : i ∉ A := by simpa [outside] using hKV hk
  exact hn hi

end ThreeHalvesSearch
```
