```lean
namespace IncomingFiberDescent

attribute [local instance] Classical.propDecidable

private theorem level {W : Type} [Fintype W] (d t w : W → ℕ)
    (h : (∑ b, t b * w b) < 2 * ∑ b, d b * w b) :
    ∃ n : ℕ, (∑ b, if n < t b then w b else 0) <
      2 * ∑ b, if n < d b then w b else 0 := by
  classical
  let B := ∑ b, (d b + t b)
  have bound (b : W) : d b + t b ≤ B :=
    Finset.single_le_sum (f := fun c => d c + t c)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  have layers (f : W → ℕ) (hf : ∀ b, f b ≤ B) :
      (∑ n ∈ Finset.range B, ∑ b, if n < f b then w b else 0) =
        ∑ b, f b * w b := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    have he : (Finset.range B).filter (fun n => n < f b) = Finset.range (f b) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range]
      have := hf b
      omega
    simp [← Finset.sum_filter, he]
  by_contra! hn
  have hh := Finset.sum_le_sum (s := Finset.range B) (fun n _ => hn n)
  rw [← Finset.mul_sum, layers d (fun b => by have := bound b; omega),
    layers t (fun b => by have := bound b; omega)] at hh
  exact h.not_ge hh

private theorem covered {W : Type} [Fintype W] [DecidableEq W]
    (r : W → W → Prop) (a : W) (w : W → ℕ) :
    (firstNeighbors r a ∪ secondNeighbors r a).sum w =
      (firstNeighbors r a).sum w + (secondNeighbors r a).sum w := by
  apply Finset.sum_union
  apply Finset.disjoint_left.mpr
  intro b hf hs
  simp only [firstNeighbors, secondNeighbors, Finset.mem_filter, Finset.mem_univ,
    true_and] at hf hs
  exact hs.2.1 hf

/-- If the incoming mass from each fiber depends only on the target's fiber,
a strict counterexample descends to an oriented subrelation on the fiber indices.
The strict weights `w` need not be constant on fibers or invariant under any
automorphisms. The descended weights are their fiber totals. -/
theorem descend_incoming_regular {I W : Type} [Fintype I] [Fintype W]
    (r : W → W → Prop) (hr : IsOriented r) (p : W → I)
    (μ : W → ℕ) (hm : ∀ i, ∃ a, p a = i ∧ 0 < μ a)
    (d : I → I → ℕ) (hd : IsOriented (fun i j => 0 < d i j))
    (hin : ∀ i b, (∑ a, if p a = i ∧ r a b then μ a else 0) = d i (p b))
    (w : W → ℕ)
    (bad : ∀ a, (secondNeighbors r a).sum w < (firstNeighbors r a).sum w) :
    let x := fun j => ∑ b, if p b = j then w b else 0
    ∃ s : I → I → Prop, IsOriented s ∧ (∀ i j, s i j → 0 < d i j) ∧
      ∀ i, (secondNeighbors s i).sum x < (firstNeighbors s i).sum x := by
  classical
  let x (j : I) := ∑ b, if p b = j then w b else 0
  let B (i : I) := Finset.univ.filter (fun a : W => p a = i)
  let F (a : W) := firstNeighbors r a
  let C (a : W) := F a ∪ secondNeighbors r a
  let count (G : W → Finset W) (i : I) (b : W) :=
    ((B i).filter (fun a => b ∈ G a)).sum μ
  have firstCount (i : I) (b : W) : count F i b = d i (p b) := by
    rw [← hin i b]
    simp only [count, B, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : p a = i <;> by_cases e : r a b <;> simp [h, e, F, firstNeighbors]
  have direct (i : I) (b : W) : d i (p b) ≤ count C i b := by
    rw [← firstCount i b]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro a ha
    obtain ⟨hi, hf⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hi, Finset.mem_union_left _ hf⟩
  have step (i k : I) (b : W) (h : 0 < d k (p b)) : d i k ≤ count C i b := by
    have ne : (B k).filter (fun c => b ∈ F c) ≠ ∅ := by
      intro he
      have hz : count F k b = 0 := by simp [count, he]
      rw [firstCount k b] at hz
      omega
    obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr ne
    obtain ⟨hb, hf⟩ := Finset.mem_filter.mp hc
    have hpc : p c = k := (Finset.mem_filter.mp hb).2
    have hcb : r c b := by simpa [F, firstNeighbors] using hf
    calc
      d i k = count F i c := by rw [firstCount i c, hpc]
      _ ≤ count C i b := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
        intro a ha
        obtain ⟨hi, hac⟩ := Finset.mem_filter.mp ha
        refine Finset.mem_filter.mpr ⟨hi, ?_⟩
        have e : r a c := by simpa [F, firstNeighbors] using hac
        by_cases hab : r a b
        · exact Finset.mem_union_left _ (by simpa [F, firstNeighbors] using hab)
        · have hne : b ≠ a := by rintro rfl; exact hr.asymmetric e hcb
          apply Finset.mem_union_right
          simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hne, hab, c, e, hcb⟩
  have exchange (G : W → Finset W) (S : Finset W) :
      (∑ b, (S.filter (fun a => b ∈ G a)).sum μ * w b) =
        ∑ a ∈ S, μ a * (G a).sum w := by
    simp only [Finset.sum_filter, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    have he : Finset.univ.filter (fun b => b ∈ G a) = G a := by ext; simp
    calc
      (∑ b, (if b ∈ G a then μ a else 0) * w b) =
          ∑ b ∈ Finset.univ.filter (fun b => b ∈ G a), μ a * w b := by
            simp only [Finset.sum_filter, ite_mul, zero_mul]
      _ = μ a * (G a).sum w := by rw [he, Finset.mul_sum]
  have strict (i : I) :
      (∑ b, count C i b * w b) < 2 * ∑ b, d i (p b) * w b := by
    have ex (G : W → Finset W) :
        (∑ b, count G i b * w b) = ∑ a ∈ B i, μ a * (G a).sum w :=
      exchange G (B i)
    simp_rw [← firstCount i]
    rw [ex C, ex F, Finset.mul_sum]
    have row (a : W) : (C a).sum w < 2 * (F a).sum w := by
      dsimp only [C, F]
      rw [covered r a w, two_mul]
      exact Nat.add_lt_add_left (bad a) _
    obtain ⟨a, ha, hp⟩ := hm i
    apply Finset.sum_lt_sum
    · intro b _
      calc
        μ b * (C b).sum w ≤ μ b * (2 * (F b).sum w) :=
          Nat.mul_le_mul_left _ (row b).le
        _ = 2 * (μ b * (F b).sum w) := by ring
    · refine ⟨a, by simp [B, ha], ?_⟩
      calc
        μ a * (C a).sum w < μ a * (2 * (F a).sum w) :=
          mul_lt_mul_of_pos_left (row a) hp
        _ = 2 * (μ a * (F a).sum w) := by ring
  choose n hn using fun i => level (fun b => d i (p b)) (count C i) w (strict i)
  let s (i j : I) : Prop := n i < d i j
  have sub (i j : I) (h : s i j) : 0 < d i j := (Nat.zero_le _).trans_lt h
  change ∃ s : I → I → Prop, IsOriented s ∧ (∀ i j, s i j → 0 < d i j) ∧
    ∀ i, (secondNeighbors s i).sum x < (firstNeighbors s i).sum x
  refine ⟨s, ⟨fun i h => hd.loopless i (sub i i h),
    fun {i j} h g => hd.asymmetric (sub i j h) (sub j i g)⟩, sub, ?_⟩
  intro i
  have fiberSum (S : Finset I) : S.sum x = ∑ b, if p b ∈ S then w b else 0 := by
    dsimp only [x]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by simp
  have ef : (firstNeighbors s i).sum x =
      ∑ b, if n i < d i (p b) then w b else 0 := by
    rw [fiberSum]
    simp only [firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, s]
  let U := firstNeighbors s i ∪ secondNeighbors s i
  have reaches (b : W) (hb : p b ∈ U) : n i < count C i b := by
    rcases Finset.mem_union.mp hb with hf | hs
    · have h : n i < d i (p b) := by simpa [firstNeighbors, s] using hf
      exact h.trans_le (direct i b)
    · simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      obtain ⟨_, _, k, hik, hkj⟩ := hs
      exact (show n i < d i k from hik).trans_le (step i k b (sub k (p b) hkj))
  have ec : U.sum x ≤ ∑ b, if n i < count C i b then w b else 0 := by
    rw [fiberSum]
    apply Finset.sum_le_sum
    intro b _
    by_cases h : p b ∈ U
    · simp [h, reaches b h]
    · simp [h]
  have hlt := ec.trans_lt (hn i)
  change (firstNeighbors s i ∪ secondNeighbors s i).sum x <
    2 * (∑ b, if n i < d i (p b) then w b else 0) at hlt
  rw [← ef, covered s i x, two_mul] at hlt
  exact Nat.lt_of_add_lt_add_left hlt

end IncomingFiberDescent
```
