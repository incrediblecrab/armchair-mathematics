```lean
namespace ParitySupport

open Matrix

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]

theorem lift_gap (r : V → V → Prop) (p : V → I) (Q : Matrix I I ℚ)
    (block : ∀ a j, (∑ b : V, if p b = j then
      (Problem.signedNeighbor r a b : ℚ) else 0) = Q (p a) j)
    (z : I → ℚ) (a : V) :
    (Q *ᵥ z) (p a) = ∑ b : V, (Problem.signedNeighbor r a b : ℚ) * z (p b) := by
  classical
  change (∑ j, Q (p a) j * z j) = _
  simp_rw [← block a, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by simp [ite_mul]

theorem fill_face (Q : Matrix I I ℚ) (z : I → ℚ) (j₀ : I)
    (hz : ∀ j, 0 ≤ z j) (hzero : z j₀ = 0) (hg : ∀ i, 0 < (Q *ᵥ z) i) :
    ∃ x : I → ℚ, x j₀ = 0 ∧ (∀ j, j ≠ j₀ → 0 < x j) ∧
      ∀ i, 0 < (Q *ᵥ x) i := by
  classical
  let e (j : I) : ℚ := if j = j₀ then 0 else 1
  let f (i : I) := |(Q *ᵥ e) i| / (Q *ᵥ z) i
  have hf (i : I) : 0 ≤ f i := div_nonneg (abs_nonneg _) (hg i).le
  let C : ℚ := 1 + ∑ i, f i
  have hC : 0 < C :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => hf i)
  refine ⟨fun j => C * z j + e j, by simp [hzero, e], ?_, ?_⟩
  · intro j hj
    simpa [e, hj] using add_pos_of_nonneg_of_pos (mul_nonneg hC.le (hz j))
      (show (0 : ℚ) < 1 by norm_num)
  · intro i
    have hs : f i ≤ ∑ j, f j :=
      Finset.single_le_sum (s := Finset.univ) (fun j _ => hf j) (Finset.mem_univ i)
    have hlt : f i < C := by dsimp only [C]; linarith
    have hb : |(Q *ᵥ e) i| < C * (Q *ᵥ z) i := (div_lt_iff₀ (hg i)).mp hlt
    have he : (Q *ᵥ (fun j => C * z j + e j)) i =
        C * (Q *ᵥ z) i + (Q *ᵥ e) i := by
      change (∑ j, Q i j * (C * z j + e j)) =
        C * (∑ j, Q i j * z j) + ∑ j, Q i j * e j
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [he]
    linarith only [hb, neg_le_abs ((Q *ᵥ e) i)]

theorem delete_one_fiber [Nonempty V]
    (r : V → V → Prop) (p : V → I) (onto : Function.Surjective p)
    (Q : Matrix I I ℚ)
    (block : ∀ a j, (∑ b : V, if p b = j then
      (Problem.signedNeighbor r a b : ℚ) else 0) = Q (p a) j)
    (z : I → ℚ) (j₀ : I) (hz : ∀ j, 0 ≤ z j) (hzero : z j₀ = 0)
    (hg : ∀ i, 0 < (Q *ᵥ z) i) :
    let s := Finset.univ.filter fun a : V => p a ≠ j₀
    s.Nonempty ∧ s.card < Fintype.card V ∧
      ∃ x : I → ℚ, (∀ a : s, 0 < x (p a.val)) ∧ ∀ a : s,
        0 < ∑ b : s, (Problem.signedNeighbor (fun i j : s => r i.val j.val) a b : ℚ) *
          x (p b.val) := by
  classical
  let s := Finset.univ.filter fun a : V => p a ≠ j₀
  change s.Nonempty ∧ s.card < Fintype.card V ∧ _
  obtain ⟨x, hx₀, hxpos, hxg⟩ := fill_face Q z j₀ hz hzero hg
  have mem (a : V) : a ∈ s ↔ p a ≠ j₀ := by simp [s]
  have zero_out (a : V) (ha : a ∉ s) : x (p a) = 0 := by
    have h : p a = j₀ := by by_contra hn; exact ha ((mem a).mpr hn)
    rw [h, hx₀]
  have gap (a : V) : 0 < ∑ b : V, (Problem.signedNeighbor r a b : ℚ) * x (p b) := by
    rw [← lift_gap r p Q block x a]
    exact hxg _
  have hs : s.Nonempty := by
    by_contra hn
    have none (b : V) : x (p b) = 0 := zero_out b (fun hb => hn ⟨b, hb⟩)
    have h := gap (Classical.choice ‹Nonempty V›)
    simp [none] at h
  have hproper : s ≠ Finset.univ := by
    intro he
    obtain ⟨a, ha⟩ := onto j₀
    have hm : a ∈ s := by rw [he]; exact Finset.mem_univ _
    exact (mem a).mp hm ha
  have hcard : s.card < Fintype.card V := by
    simpa only [Finset.card_univ] using
      Finset.card_lt_card (lt_of_le_of_ne (Finset.subset_univ s) hproper)
  refine ⟨hs, hcard, x, fun a => hxpos _ ((mem a.val).mp a.property), ?_⟩
  let e : (↥s) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let R (i j : s) := r i.val j.val
  intro a
  let f (b : V) := (Problem.signedNeighbor r a.val b : ℚ) * x (p b)
  have restrict_sum : (∑ b : V, f b) = ∑ b : s, f b.val := by
    calc
      _ = ∑ b ∈ s, f b := by
        symm
        apply Finset.sum_subset (Finset.subset_univ s)
        intro b _ hb
        simp [f, zero_out b hb]
      _ = _ := by
        symm
        apply Finset.sum_bij (fun (b : s) _ => b.val)
        · exact fun b _ => b.property
        · exact fun _ _ _ _ he => Subtype.ext he
        · exact fun b hb => ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩
        · exact fun _ _ => rfl
  have g : 0 < ∑ b : s, f b.val := restrict_sum ▸ gap a.val
  apply g.trans_le
  apply Finset.sum_le_sum
  intro b _
  apply mul_le_mul_of_nonneg_right _ (hxpos _ ((mem b.val).mp b.property)).le
  have h := Problem.PooledGlue.surviving_entry e r R
    (fun _ _ h => h) a b (fun _ h => h)
  exact_mod_cast h

end ParitySupport
```
