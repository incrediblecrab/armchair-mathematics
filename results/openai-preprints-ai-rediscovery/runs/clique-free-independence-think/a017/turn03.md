```lean
open scoped BigOperators

private theorem port_relabel_same_card {V : Type*} [Fintype V] [DecidableEq V]
    {s t : Finset V} (hst : s.card = t.card) :
    ∃ e : Equiv.Perm V, s.image e = t := by
  classical
  let sc : Finset V := Finset.univ \ s
  let tc : Finset V := Finset.univ \ t
  have hc : sc.card = tc.card := by
    change (Finset.univ \ s).card = (Finset.univ \ t).card
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s),
      Finset.card_sdiff_of_subset (Finset.subset_univ t), hst]
  let f : s ≃ t := Fintype.equivOfCardEq (by simpa using hst)
  let g : sc ≃ tc := Fintype.equivOfCardEq (by simpa using hc)
  let q (x : V) : V := if hx : x ∈ s then (f ⟨x, hx⟩).val
    else (g ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).val
  have qin (x : s) : q x = (f x).val := by simp [q, x.property]
  have qout (x : sc) : q x = (g x).val := by
    have hx : (x : V) ∉ s := (Finset.mem_sdiff.mp x.property).2
    simp [q, hx]
  have sur : Function.Surjective q := by
    intro y
    by_cases hy : y ∈ t
    · obtain ⟨x, hx⟩ := f.surjective ⟨y, hy⟩
      exact ⟨x, (qin x).trans (congrArg Subtype.val hx)⟩
    · obtain ⟨x, hx⟩ := g.surjective ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩
      exact ⟨x, (qout x).trans (congrArg Subtype.val hx)⟩
  have inj : Function.Injective q := by
    first
    | exact Finite.injective_iff_surjective.mpr sur
    | exact (Finite.injective_iff_surjective q).mpr sur
    | exact?
  let e := Equiv.ofBijective q ⟨inj, sur⟩
  refine ⟨e, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    change q x ∈ t
    have he : q x = (f ⟨x, hx⟩).val := qin ⟨x, hx⟩
    rw [he]
    exact (f ⟨x, hx⟩).property
  · intro hy
    obtain ⟨x, hx⟩ := f.surjective ⟨y, hy⟩
    exact Finset.mem_image.mpr ⟨x, x.property, (qin x).trans (congrArg Subtype.val hx)⟩

/-- For two port gadgets, take `F` and `H` to be their independent `k`-sets.
The identity counts surviving sets over all overlays. The second conclusion
supplies the good half of the permutations required by `clique_safe_port_overlay`. -/
theorem port_overlay_moment_and_avoidance
    {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (F H : Finset (Finset V)) (hF : ∀ s ∈ F, s.card = k)
    (hH : ∀ t ∈ H, t.card = k) :
    let survivors := fun σ : Equiv.Perm V => (F.filter (fun s => s.image σ ∈ H)).card
    (Fintype.card V).choose k * (∑ σ : Equiv.Perm V, survivors σ) =
        F.card * H.card * Fintype.card (Equiv.Perm V) ∧
      (k ≤ Fintype.card V → 2 * F.card * H.card ≤ (Fintype.card V).choose k →
        Fintype.card (Equiv.Perm V) ≤
          2 * ((Finset.univ : Finset (Equiv.Perm V)).filter (fun σ => survivors σ = 0)).card) := by
  classical
  let U := (Finset.univ : Finset V).powersetCard k
  let N := Fintype.card (Equiv.Perm V)
  let ov (σ : Equiv.Perm V) := (F.filter (fun s => s.image σ ∈ H)).card
  let hit (σ : Equiv.Perm V) (s t : Finset V) : ℕ := if s.image σ = t then 1 else 0
  let E (s t : Finset V) := ∑ σ : Equiv.Perm V, hit σ s t
  have hU : U.card = (Fintype.card V).choose k := by simp [U, Finset.card_powersetCard]
  have same (s t u : Finset V) (htu : t.card = u.card) : E s t = E s u := by
    obtain ⟨e, he⟩ := port_relabel_same_card htu
    let p : Equiv.Perm (Equiv.Perm V) :=
      { toFun := fun σ => σ.trans e
        invFun := fun σ => σ.trans e.symm
        left_inv := by
          intro σ
          apply Equiv.ext
          intro x
          exact e.symm_apply_apply (σ x)
        right_inv := by
          intro σ
          apply Equiv.ext
          intro x
          exact e.apply_symm_apply (σ x) }
    have hi (σ : Equiv.Perm V) : s.image (p σ) = (s.image σ).image e := by
      rw [Finset.image_image]
      rfl
    have heq (σ : Equiv.Perm V) : s.image (p σ) = u ↔ s.image σ = t := by
      rw [hi, ← he]
      constructor
      · intro h
        have hh := congrArg (fun z : Finset V => z.image e.symm) h
        simpa [Finset.image_image, Function.comp_def] using hh
      · intro h
        rw [h]
    calc
      E s t = ∑ σ : Equiv.Perm V, hit (p σ) s u := by
        apply Finset.sum_congr rfl
        intro σ _
        simp only [hit, heq σ]
      _ = E s u := Equiv.sum_comp p (fun σ : Equiv.Perm V => hit σ s u)
  have row {s t : Finset V} (hs : s.card = k) (ht : t.card = k) :
      U.card * E s t = N := calc
    _ = ∑ _u ∈ U, E s t := by simp
    _ = ∑ u ∈ U, E s u := Finset.sum_congr rfl fun u hu =>
      same s t u (ht.trans (Finset.mem_powersetCard.mp hu).2.symm)
    _ = ∑ σ : Equiv.Perm V, ∑ u ∈ U, hit σ s u := by
      unfold E
      rw [Finset.sum_comm]
    _ = ∑ _σ : Equiv.Perm V, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro σ _
      have hi : s.image σ ∈ U := Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.card_image_of_injective _ σ.injective).trans hs⟩
      simp [hit, hi]
    _ = N := by simp [N]
  have ov_sum (σ : Equiv.Perm V) : ov σ = ∑ s ∈ F, ∑ t ∈ H, hit σ s t := calc
    _ = ∑ _s ∈ F.filter (fun s => s.image σ ∈ H), (1 : ℕ) := by simp [ov]
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : s.image σ ∈ H <;> simp [hit, h]
  have re : (∑ σ : Equiv.Perm V, ov σ) = ∑ s ∈ F, ∑ t ∈ H, E s t := by
    simp_rw [ov_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    unfold E
    rw [Finset.sum_comm]
  have total : U.card * (∑ σ : Equiv.Perm V, ov σ) = F.card * H.card * N := by
    rw [re, Finset.mul_sum]
    calc
      _ = ∑ _s ∈ F, ∑ _t ∈ H, N := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t ht => row (hF s hs) (hH t ht)
      _ = _ := by simp [Nat.mul_assoc]
  refine ⟨by simpa only [hU] using total, ?_⟩
  intro hk hcnt
  let good := (Finset.univ : Finset (Equiv.Perm V)).filter (fun σ => ov σ = 0)
  let bad := (Finset.univ : Finset (Equiv.Perm V)) \ good
  have bcard : bad.card = N - good.card := by
    simpa [bad, N] using Finset.card_sdiff_of_subset (Finset.subset_univ good)
  have gle : good.card ≤ N := Finset.card_le_univ good
  have charge : bad.card ≤ ∑ σ : Equiv.Perm V, ov σ := calc
    _ = ∑ _σ ∈ bad, (1 : ℕ) := by simp
    _ ≤ ∑ σ ∈ bad, ov σ := by
      apply Finset.sum_le_sum
      intro σ hσ
      have hne : ov σ ≠ 0 := fun hz =>
        (Finset.mem_sdiff.mp hσ).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
      omega
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad)
      (fun _ _ _ => Nat.zero_le _)
  have hpos : 0 < U.card := by rw [hU]; exact Nat.choose_pos hk
  have lim : U.card * (2 * ∑ σ : Equiv.Perm V, ov σ) ≤ U.card * N := calc
    _ = 2 * (U.card * ∑ σ : Equiv.Perm V, ov σ) := by ring
    _ = (2 * F.card * H.card) * N := by rw [total]; ring
    _ ≤ _ := Nat.mul_le_mul_right N (by simpa only [hU] using hcnt)
  have half : 2 * (∑ σ : Equiv.Perm V, ov σ) ≤ N := by
    by_contra! hh
    exact (not_lt_of_ge lim) (Nat.mul_lt_mul_of_pos_left hh hpos)
  change N ≤ 2 * good.card
  omega
```
