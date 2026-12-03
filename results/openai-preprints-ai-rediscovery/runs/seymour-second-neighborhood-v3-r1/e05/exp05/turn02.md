```lean
namespace ModuleReduction

open _root_.Problem.Problem

variable {V : Type} [Fintype V]

abbrev induced (r : V → V → Prop) (K : Finset V) (a b : ↥K) : Prop :=
  r a.val b.val

def UniformIn (r : V → V → Prop) (K : Finset V) : Prop :=
  ∀ a, a ∉ K → ∀ i ∈ K, ∀ j ∈ K, r a i ↔ r a j

noncomputable def keep (K : Finset V) (t : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun j => j ∉ K ∨ j = t)

@[simp] theorem mem_keep {K : Finset V} {t j : V} :
    j ∈ keep K t ↔ j ∉ K ∨ j = t := by
  classical
  simp [keep]

noncomputable def collapse (K : Finset V) (t j : V) : ↥(keep K t) := by
  classical
  exact if h : j ∈ K then ⟨t, mem_keep.mpr (Or.inr rfl)⟩
    else ⟨j, mem_keep.mpr (Or.inl h)⟩

theorem collapse_in (K : Finset V) (t : V) {j : V} (hj : j ∈ K) :
    (collapse K t j).val = t := by
  classical
  simp [collapse, hj]

theorem collapse_out (K : Finset V) (t : V) {j : V} (hj : j ∉ K) :
    (collapse K t j).val = j := by
  classical
  simp [collapse, hj]

theorem collapse_surj (K : Finset V) (t : V) :
    Function.Surjective (collapse K t) := by
  intro a
  refine ⟨a.val, Subtype.ext ?_⟩
  by_cases ha : a.val ∈ K
  · exact (collapse_in K t ha).trans
      (((mem_keep.mp a.property).resolve_left (fun hn => hn ha)).symm)
  · exact collapse_out K t ha

theorem mem_second_iff {r : V → V → Prop} {a b : V} :
    b ∈ secondNeighbors r a ↔ b ≠ a ∧ ¬r a b ∧ ∃ c, r a c ∧ r c b := by
  classical
  simp [secondNeighbors]

theorem signed_mono {W : Type} [Fintype W]
    {r : V → V → Prop} {s : W → W → Prop} {i j : V} {a b : W}
    (hf : r i j ↔ s a b)
    (hs : b ∈ secondNeighbors s a → j ∈ secondNeighbors r i) :
    signedNeighbor r i j ≤ signedNeighbor s a b := by
  classical
  simp only [signedNeighbor, firstNeighbors, Finset.mem_filter,
    Finset.mem_univ, true_and, hf]
  by_cases hn : b ∈ secondNeighbors s a
  · simp [hn, hs hn]
  · by_cases ho : j ∈ secondNeighbors r i <;> simp [hn, ho] <;> omega

theorem restrict_entry (r : V → V → Prop) (K : Finset V) (a b : ↥K) :
    signedNeighbor r a.val b.val ≤ signedNeighbor (induced r K) a b := by
  refine signed_mono Iff.rfl ?_
  intro hb
  obtain ⟨hne, hn, c, hac, hcb⟩ := mem_second_iff.mp hb
  exact mem_second_iff.mpr ⟨fun e => hne (Subtype.ext e), hn, c.val, hac, hcb⟩

theorem outsider_entry {r : V → V → Prop} {K : Finset V}
    (hu : UniformIn r K) {t : V} (ht : t ∈ K)
    (a : ↥(keep K t)) (ha : a.val ∉ K) (j : V) :
    signedNeighbor r a.val j ≤
      signedNeighbor (induced r (keep K t)) a (collapse K t j) := by
  classical
  by_cases hj : j ∈ K
  · have hf := hu a.val ha j hj t ht
    refine signed_mono (by simpa only [induced, collapse_in K t hj] using hf) ?_
    intro hb
    obtain ⟨_, hn, c, hac, hcb⟩ := mem_second_iff.mp hb
    change ¬ r a.val (collapse K t j).val at hn
    change r c.val (collapse K t j).val at hcb
    rw [collapse_in K t hj] at hn hcb
    have hc : c.val ∉ K := fun h => hn ((hu a.val ha c.val h t ht).mp hac)
    exact mem_second_iff.mpr
      ⟨fun e => ha (e ▸ hj), fun h => hn (hf.mp h), c.val, hac,
        (hu c.val hc j hj t ht).mpr hcb⟩
  · simpa only [collapse_out K t hj] using
      restrict_entry r (keep K t) a (collapse K t j)

theorem signed_diag {r : V → V → Prop} (hr : IsOriented r) (v : V) :
    signedNeighbor r v v = 0 := by
  classical
  simp [signedNeighbor, firstNeighbors, mem_second_iff, hr.loopless]

theorem induced_oriented {r : V → V → Prop} (hr : IsOriented r) (K : Finset V) :
    IsOriented (induced r K) :=
  ⟨fun a => hr.loopless a.val, fun {_ _} h => hr.asymmetric h⟩

noncomputable def gap (r : V → V → Prop) (x : V → ℤ) (a : V) : ℤ :=
  ∑ j, signedNeighbor r a j * x j

noncomputable def push {W : Type} (p : V → W) (x : V → ℤ) (b : W) : ℤ := by
  classical
  exact ∑ j, if p j = b then x j else 0

theorem push_pos {W : Type} (p : V → W) (hp : Function.Surjective p)
    (x : V → ℤ) (hx : ∀ j, 0 < x j) (b : W) : 0 < push p x b := by
  classical
  obtain ⟨j, hj⟩ := hp b
  unfold push
  apply Finset.sum_pos'
  · intro i _
    split
    · exact (hx i).le
    · exact le_rfl
  · exact ⟨j, Finset.mem_univ _, by simpa [hj] using hx j⟩

theorem sum_push {W : Type} [Fintype W] (p : V → W) (x : V → ℤ) (f : W → ℤ) :
    (∑ b, f b * push p x b) = ∑ j, f (p j) * x j := by
  classical
  simp only [push, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

theorem sum_lift [DecidableEq V] (K : Finset V) (f : ↥K → ℤ) :
    (∑ j : V, if h : j ∈ K then f ⟨j,h⟩ else 0) = ∑ b : ↥K, f b := by
  classical
  calc
    _ = ∑ j : V, ∑ b : ↥K, (if b.val = j then f b else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ K
      · have he (b : ↥K) : b.val = j ↔ b = ⟨j,hj⟩ := Subtype.ext_iff.symm
        simp [hj, he]
      · have he (b : ↥K) : b.val ≠ j := fun h => hj (h ▸ b.property)
        simp [hj, he]
    _ = _ := by rw [Finset.sum_comm]; simp

theorem gap_outside {r : V → V → Prop} {K : Finset V}
    (hu : UniformIn r K) {t : V} (ht : t ∈ K)
    (x : V → ℤ) (hx : ∀ j, 0 ≤ x j)
    (a : ↥(keep K t)) (ha : a.val ∉ K) :
    gap r x a.val ≤ gap (induced r (keep K t)) (push (collapse K t) x) a := by
  unfold gap
  rw [sum_push]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (outsider_entry hu ht a ha j) (hx j)

theorem gap_representative {r : V → V → Prop} (hr : IsOriented r)
    {K : Finset V} {t : V} (x : V → ℤ) (hx : ∀ j, 0 ≤ x j)
    (a : ↥(keep K t)) (ha : a.val ∈ K) :
    gap r x a.val ≤ gap (induced r (keep K t)) (push (collapse K t) x) a +
      gap (induced r K) (fun b => x b.val) ⟨a.val,ha⟩ := by
  classical
  unfold gap
  rw [sum_push, ← sum_lift K (fun b =>
    signedNeighbor (induced r K) ⟨a.val,ha⟩ b * x b.val), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j ∈ K
  · have eq : collapse K t j = a := Subtype.ext ((collapse_in K t hj).trans
        (((mem_keep.mp a.property).resolve_left (fun hn => hn ha)).symm))
    rw [dif_pos hj, eq, signed_diag (induced_oriented hr _) a, zero_mul, zero_add]
    exact mul_le_mul_of_nonneg_right
      (restrict_entry r K ⟨a.val,ha⟩ ⟨j,hj⟩) (hx j)
  · rw [dif_neg hj, add_zero]
    apply mul_le_mul_of_nonneg_right _ (hx j)
    simpa only [collapse_out K t hj] using
      restrict_entry r (keep K t) a (collapse K t j)

def Obstruction (r : V → V → Prop) (x : V → ℤ) : Prop :=
  IsOriented r ∧ (∀ j, 0 < x j) ∧ ∀ i, 0 < gap r x i

theorem smaller_of_uniform {r : V → V → Prop} {x : V → ℤ}
    (hbad : Obstruction r x) {K : Finset V} (hu : UniformIn r K)
    (hsize : 1 < K.card) (hproper : K ≠ Finset.univ) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (s : W → W → Prop) (y : W → ℤ),
      Fintype.card W < Fintype.card V ∧ Obstruction s y := by
  classical
  obtain ⟨hr, hx, hb⟩ := hbad
  have small (s : Finset V) (hs : s ≠ Finset.univ) : Fintype.card ↥s < Fintype.card V := by
    have hh : s ⊂ Finset.univ := lt_of_le_of_ne (Finset.subset_univ _) hs
    simpa using Finset.card_lt_card hh
  by_cases hi : ∀ i : ↥K, 0 < gap (induced r K) (fun b => x b.val) i
  · have hne : K.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hj⟩ := hne
    exact ⟨↥K, inferInstance, ⟨⟨j,hj⟩⟩, induced r K, fun b => x b.val,
      small K hproper, induced_oriented hr K, fun b => hx b.val, hi⟩
  · push_neg at hi
    obtain ⟨t, ht⟩ := hi
    have hk : keep K t.val ≠ Finset.univ := by
      intro he
      have hsub : K ⊆ {t.val} := by
        intro j hj
        have hm : j ∈ keep K t.val := by rw [he]; exact Finset.mem_univ _
        exact Finset.mem_singleton.mpr ((mem_keep.mp hm).resolve_left (fun hn => hn hj))
      have hc := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hc
      omega
    refine ⟨↥(keep K t.val), inferInstance, ⟨collapse K t.val t.val⟩, induced r _,
      push (collapse K t.val) x, small _ hk, induced_oriented hr _,
      push_pos _ (collapse_surj K t.val) x hx, ?_⟩
    intro a
    by_cases ha : a.val ∈ K
    · have he : a.val = t.val := (mem_keep.mp a.property).resolve_left (fun hn => hn ha)
      have ht' : (⟨a.val,ha⟩ : ↥K) = t := Subtype.ext he
      have h := gap_representative hr x (fun j => (hx j).le) a ha
      rw [ht'] at h
      linarith only [h, ht, hb a.val]
    · exact lt_of_lt_of_le (hb a.val)
        (gap_outside hu t.property x (fun j => (hx j).le) a ha)

end ModuleReduction
```
