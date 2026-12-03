```lean
namespace OneVertexTransfer

open _root_.Problem.Problem

variable {V : Type} [Fintype V]

theorem blocking_row (A : V → V → ℚ) (x : V → ℚ)
    (hx : ∀ i, 0 < x i)
    (hsupport : ∀ u : V → ℚ, (∀ j, 0 ≤ u j) →
      (∀ i, 0 < ∑ j, A i j * u j) → ∀ j, 0 < u j)
    {s t : V} (hst : s ≠ t) (k : ℚ) (hk : 0 ≤ k) :
    ∃ i, (∑ j, A i j * x j) + A i t * k ≤ A i s * x s := by
  classical
  let u (j : V) := (x j - (if j = s then x s else 0)) + (if j = t then k else 0)
  have hu (j : V) : 0 ≤ u j := by
    apply add_nonneg
    · by_cases h : j = s
      · simp [h]
      · simpa [h] using (hx j).le
    · split
      · exact hk
      · exact le_rfl
  have he (i : V) :
      (∑ j, A i j * u j) = (∑ j, A i j * x j) - A i s * x s + A i t * k := by
    simp [u, mul_add, mul_sub, mul_ite, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  by_contra! h
  have hp := hsupport u hu (fun i => by rw [he]; linarith only [h i]) s
  simpa [u, hst] using hp

theorem nested_blockers (a b g : V → ℚ) (m : ℚ) (hm : 0 < m)
    (hg : ∀ i, 0 < g i)
    (ha : ∀ i, a i = -1 ∨ a i = 0 ∨ a i = 1)
    (hb : ∀ i, b i = -1 ∨ b i = 0 ∨ b i = 1)
    (hnest : ∀ i, a i = 1 → b i = 1)
    (hblock : ∀ k : ℚ, 0 ≤ k → ∃ i, g i + b i * k ≤ a i * m) :
    ∃ i j, a i = 1 ∧ b i = 1 ∧ a j = 0 ∧ b j = -1 ∧ g i + g j ≤ m := by
  classical
  obtain ⟨i₀, h₀⟩ := hblock 0 le_rfl
  simp only [mul_zero, add_zero] at h₀
  have hai : a i₀ = 1 := by
    rcases ha i₀ with h | h | h
    · rw [h] at h₀; linarith [hg i₀]
    · rw [h] at h₀; linarith [hg i₀]
    · exact h
  obtain ⟨j₀, hₘ⟩ := hblock m hm.le
  have habj : a j₀ = 0 ∧ b j₀ = -1 := by
    by_cases h : a j₀ = 1
    · rw [h, hnest j₀ h] at hₘ
      linarith [hg j₀]
    · rcases ha j₀ with p | p | p <;> rcases hb j₀ with q | q | q <;>
        first | exact ⟨p, q⟩ | exact (h p).elim | (rw [p, q] at hₘ; linarith [hg j₀])
  let I := Finset.univ.filter (fun i => a i = 1)
  let J := Finset.univ.filter (fun j => a j = 0 ∧ b j = -1)
  have memI (i : V) : i ∈ I ↔ a i = 1 := by simp [I]
  have memJ (j : V) : j ∈ J ↔ a j = 0 ∧ b j = -1 := by simp [J]
  obtain ⟨i, hi, him⟩ := Finset.exists_min_image I g ⟨i₀, (memI _).mpr hai⟩
  obtain ⟨j, hj, hjm⟩ := Finset.exists_min_image J g ⟨j₀, (memJ _).mpr habj⟩
  have hgi : g i ≤ m := (him i₀ ((memI _).mpr hai)).trans (by simpa [hai] using h₀)
  have hgj : g j ≤ m := by
    have hh := hjm j₀ ((memJ _).mpr habj)
    rw [habj.1, habj.2] at hₘ
    linarith
  refine ⟨i, j, (memI _).mp hi, hnest i ((memI _).mp hi),
    ((memJ _).mp hj).1, ((memJ _).mp hj).2, ?_⟩
  by_contra! hsum
  let k := (m - g i + g j) / 2
  have hk : 0 ≤ k := by dsimp [k]; linarith [hg j]
  have hki : m - g i < k := by dsimp [k]; linarith
  have hkj : k < g j := by dsimp [k]; linarith
  obtain ⟨q, hq⟩ := hblock k hk
  rcases ha q with p | p | p
  · rcases hb q with h | h | h <;> rw [p, h] at hq <;> linarith [hg q]
  · rcases hb q with h | h | h
    · have hh := hjm q ((memJ _).mpr ⟨p, h⟩)
      rw [p, h] at hq
      linarith
    · rw [p, h] at hq; linarith [hg q]
    · rw [p, h] at hq; linarith [hg q]
  · have hh := him q ((memI _).mpr p)
    rw [p, hnest q p] at hq
    linarith

noncomputable abbrev coeff (r : V → V → Prop) (i j : V) : ℚ :=
  (signedNeighbor r i j : ℚ)

noncomputable def margin (r : V → V → Prop) (x : V → ℚ) (i : V) : ℚ :=
  ∑ j, coeff r i j * x j

theorem coeff_spec (r : V → V → Prop) (i j : V) :
    (coeff r i j = -1 ∨ coeff r i j = 0 ∨ coeff r i j = 1) ∧
    (coeff r i j = 1 ↔ r i j) ∧
    (coeff r i j = -1 ↔ j ∈ secondNeighbors r i) := by
  classical
  by_cases hf : r i j
  · have hs : j ∉ secondNeighbors r i := by simp [secondNeighbors, hf]
    norm_num [coeff, signedNeighbor, firstNeighbors, hf, hs]
  · by_cases hs : j ∈ secondNeighbors r i <;>
      norm_num [coeff, signedNeighbor, firstNeighbors, hf, hs]

theorem nested_incoming_inequality (r : V → V → Prop) (x : V → ℚ)
    (hx : ∀ i, 0 < x i) (hg : ∀ i, 0 < margin r x i)
    (hsupport : ∀ u : V → ℚ, (∀ j, 0 ≤ u j) →
      (∀ i, 0 < margin r u i) → ∀ j, 0 < u j)
    {s t : V} (hst : s ≠ t) (hnest : ∀ i, r i s → r i t) :
    ∃ i j, r i s ∧ r i t ∧ ¬ r j s ∧ s ∉ secondNeighbors r j ∧
      t ∈ secondNeighbors r j ∧ margin r x i + margin r x j ≤ x s := by
  obtain ⟨i, j, his, hit, hjs, hjt, hsum⟩ := nested_blockers
    (fun q => coeff r q s) (fun q => coeff r q t) (margin r x) (x s) (hx s) hg
    (fun q => (coeff_spec r q s).1) (fun q => (coeff_spec r q t).1)
    (fun q h => (coeff_spec r q t).2.1.mpr (hnest q ((coeff_spec r q s).2.1.mp h)))
    (blocking_row (coeff r) x hx hsupport hst)
  refine ⟨i, j, (coeff_spec r i s).2.1.mp his, (coeff_spec r i t).2.1.mp hit,
    ?_, ?_, (coeff_spec r j t).2.2.mp hjt, hsum⟩
  · intro h
    have he := (coeff_spec r j s).2.1.mpr h
    linarith only [he, hjs]
  · intro h
    have he := (coeff_spec r j s).2.2.mpr h
    linarith only [he, hjs]

abbrev Rest (s : V) := {i : V // i ≠ s}

abbrev away (r : V → V → Prop) (s : V) (i j : Rest s) : Prop := r i.val j.val

variable [DecidableEq V]

theorem split_deleted_sum (s : V) (f : V → ℚ) :
    (∑ j, f j) = (∑ b : Rest s, f b.val) + f s := by
  classical
  have h (j : V) : f j = (∑ b : Rest s, if b.val = j then f b.val else 0) +
      (if j = s then f s else 0) := by
    by_cases hj : j = s
    · subst j
      have hn (b : Rest s) : b.val ≠ s := b.property
      simp [hn]
    · have he (b : Rest s) : b.val = j ↔ b = ⟨j,hj⟩ :=
          ⟨fun e => Subtype.ext e, fun e => congrArg (fun c : Rest s => c.val) e⟩
      simp [he, hj]
  calc
    _ = ∑ j : V, ((∑ b : Rest s, if b.val = j then f b.val else 0) +
          (if j = s then f s else 0)) := Finset.sum_congr rfl fun j _ => h j
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]; simp

theorem coeff_delete_le (r : V → V → Prop) (s : V) (i j : Rest s) :
    coeff r i.val j.val ≤ coeff (away r s) i j := by
  classical
  have liftS : j ∈ secondNeighbors (away r s) i → j.val ∈ secondNeighbors r i.val := by
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, away]
    rintro ⟨hne, hn, k, h₁, h₂⟩
    exact ⟨fun e => hne (Subtype.ext e), hn, k.val, h₁, h₂⟩
  apply Int.cast_le.mpr
  simp only [signedNeighbor, firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  change (if r i.val j.val then (1 : ℤ) else 0) -
      (if j.val ∈ secondNeighbors r i.val then 1 else 0) ≤
    (if r i.val j.val then 1 else 0) - (if j ∈ secondNeighbors (away r s) i then 1 else 0)
  by_cases hs : j ∈ secondNeighbors (away r s) i
  · simp [hs, liftS hs]
  · by_cases ho : j.val ∈ secondNeighbors r i.val <;> simp [hs, ho]

theorem nested_after_deletion (r : V → V → Prop) (x : V → ℚ)
    (hx : ∀ i, 0 < x i) (hg : ∀ i, 0 < margin r x i)
    {s t : V} (hst : s ≠ t) (hnest : ∀ i : Rest s, r i.val s → r i.val t)
    (hdel : ∀ u : Rest s → ℚ, (∀ j, 0 < u j) →
      ¬ ∀ i, 0 < margin (away r s) u i) :
    ∃ i j : Rest s, r i.val s ∧ r i.val t ∧ ¬ r j.val s ∧
      s ∉ secondNeighbors r j.val ∧
      (⟨t,hst.symm⟩ : Rest s) ∈ secondNeighbors (away r s) j ∧
      margin (away r s) (fun z => x z.val) i + margin (away r s) (fun z => x z.val) j ≤ 0 ∧
      margin r x i.val + margin r x j.val ≤ x s := by
  classical
  let T : Rest s := ⟨t,hst.symm⟩
  let a (i : Rest s) := coeff r i.val s
  let b (i : Rest s) := coeff (away r s) i T
  let d (i : Rest s) := margin (away r s) (fun z => x z.val) i + a i * x s
  have hd (i : Rest s) : margin r x i.val ≤ d i := by
    change (∑ j : V, coeff r i.val j * x j) ≤
      (∑ j : Rest s, coeff (away r s) i j * x j.val) + coeff r i.val s * x s
    rw [split_deleted_sum s (fun j => coeff r i.val j * x j)]
    exact add_le_add (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (coeff_delete_le r s i j) (hx j.val).le) le_rfl
  have block (k : ℚ) (hk : 0 ≤ k) : ∃ i, d i + b i * k ≤ a i * x s := by
    let u (z : Rest s) := x z.val + if z = T then k else 0
    have hu (z : Rest s) : 0 < u z := by
      apply add_pos_of_pos_of_nonneg (hx z.val)
      split
      · exact hk
      · exact le_rfl
    have hh := hdel u hu
    push Not at hh
    obtain ⟨i,hi⟩ := hh
    have he : margin (away r s) u i = margin (away r s) (fun z => x z.val) i + b i * k := by
      simp [margin, u, b, mul_add, mul_ite, Finset.sum_add_distrib]
    rw [he] at hi
    refine ⟨i, ?_⟩
    dsimp only [d]
    linarith only [hi]
  obtain ⟨i,j,his,hit,hjs,hjt,hpair⟩ := nested_blockers a b d (x s) (hx s)
    (fun i => (hg i.val).trans_le (hd i))
    (fun i => (coeff_spec r i.val s).1) (fun i => (coeff_spec (away r s) i T).1)
    (fun i h => (coeff_spec (away r s) i T).2.1.mpr (hnest i ((coeff_spec r i.val s).2.1.mp h)))
    block
  refine ⟨i,j,(coeff_spec r i.val s).2.1.mp his,(coeff_spec (away r s) i T).2.1.mp hit,
    ?_, ?_, (coeff_spec (away r s) j T).2.2.mp hjt, ?_, (add_le_add (hd i) (hd j)).trans hpair⟩
  · intro h
    have he : a j = 1 := (coeff_spec r j.val s).2.1.mpr h
    linarith only [he, hjs]
  · intro h
    have he : a j = -1 := (coeff_spec r j.val s).2.2.mpr h
    linarith only [he, hjs]
  · simp only [d, his, hjs, one_mul, zero_mul, add_zero] at hpair
    linarith only [hpair]

end OneVertexTransfer
```
