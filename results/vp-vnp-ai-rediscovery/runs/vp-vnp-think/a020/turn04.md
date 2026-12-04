```lean
namespace BorderCube

noncomputable def pos {A : Type} [CommRing A] {r : ℕ}
    (s : Finset (Fin r)) (z : Fin r → A) : A :=
  ∏ i ∈ s, z i

noncomputable def neg {A : Type} [CommRing A] {r : ℕ}
    (s : Finset (Fin r)) (z : Fin r → A) : A :=
  ∏ i ∈ (Finset.univ \ s), (1 - z i)

private theorem cube_entry (F : Type) [Field F] {r : ℕ}
    (s t : Finset (Fin r)) (hc : s.card = t.card) :
    (∑ w : Fin r → Bool, pos s (fun i => if w i then (1 : F) else 0) *
      neg t (fun i => if w i then (1 : F) else 0)) =
      if s = t then 1 else 0 := by
  classical
  let bit (w : Fin r → Bool) (i : Fin r) : F := if w i then 1 else 0
  let v : Fin r → Bool := fun i => decide (i ∈ s)
  change (∑ w : Fin r → Bool, pos s (bit w) * neg t (bit w)) = _
  have nz (w : Fin r → Bool) (hw : pos s (bit w) * neg t (bit w) ≠ 0) :
      s = t ∧ w = v := by
    have hs (i : Fin r) (hi : i ∈ s) : w i = true := by
      cases h : w i with
      | true => rfl
      | false =>
        exfalso
        apply hw
        have h0 : pos s (bit w) = 0 := by
          unfold pos
          exact Finset.prod_eq_zero hi (by simp [bit, h])
        rw [h0, zero_mul]
    have ht (i : Fin r) (hi : i ∉ t) : w i = false := by
      cases h : w i with
      | false => rfl
      | true =>
        exfalso
        apply hw
        have hi' : i ∈ (Finset.univ \ t) := by simp [hi]
        have h0 : neg t (bit w) = 0 := by
          unfold neg
          exact Finset.prod_eq_zero hi' (by simp [bit, h])
        rw [h0, mul_zero]
    have hsub : s ⊆ t := by
      intro i hi
      by_contra hn
      have hh := (hs i hi).symm.trans (ht i hn)
      cases hh
    have he : s = t := Finset.eq_of_subset_of_card_le hsub (le_of_eq hc.symm)
    refine ⟨he, ?_⟩
    funext i
    by_cases hi : i ∈ s
    · simp [v, hi, hs i hi]
    · have hi' : i ∉ t := by rwa [← he]
      simp [v, hi, ht i hi']
  rw [Finset.sum_eq_single v]
  · by_cases h : s = t
    · subst t
      rw [if_pos rfl]
      have hp : pos s (bit v) = 1 := by
        unfold pos
        apply Finset.prod_eq_one
        intro i hi
        simp [bit, v, hi]
      have hn : neg s (bit v) = 1 := by
        unfold neg
        apply Finset.prod_eq_one
        intro i hi
        have hi' : i ∉ s := (Finset.mem_sdiff.mp hi).2
        simp [bit, v, hi']
      rw [hp, hn, one_mul]
    · rw [if_neg h]
      by_contra hh
      exact h (nz v hh).1
  · intro w _ hw
    by_contra hh
    exact hw (nz w hh).2
  · simp

private theorem dimension_of_specialized_pairing
    {R F K A J : Type} [CommRing R] [Field F] [Field K]
    [CommRing A] [Algebra K A] [FiniteDimensional K A] [Fintype J] [DecidableEq J]
    (sp : R →+* F) (inc : R →+* K) (hinj : Function.Injective inc)
    (u v : J → A) (readout : A →ₗ[K] K)
    (h : ∀ i j : J, ∃ c : R, inc c = readout (u i * v j) ∧
      sp c = if i = j then 1 else 0) :
    Fintype.card J ≤ Module.finrank K A := by
  classical
  choose c hc hsp using h
  let B : Matrix J J R := Matrix.of c
  let N : Matrix J J K := B.map inc
  have hb : B.map sp = (1 : Matrix J J F) := by
    ext i j
    change sp (c i j) = _
    rw [hsp i j]
    by_cases he : i = j <;> simp [Matrix.one_apply, he]
  have spdet : sp B.det = (B.map sp).det := by
    first | exact sp.map_det B | exact?
  have incdet : inc B.det = N.det := by
    first | exact inc.map_det B | exact?
  have hnz : B.det ≠ 0 := by
    intro hz
    exact zero_ne_one (calc
      (0 : F) = sp B.det := by rw [hz, map_zero]
      _ = (B.map sp).det := spdet
      _ = 1 := by rw [hb, Matrix.det_one])
  have hunit : IsUnit N.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    exact hnz (hinj (incdet.trans (hz.trans (map_zero inc).symm)))
  have hind : LinearIndependent K u := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha d
    let H : Matrix J J K := Matrix.of (fun _ j => a j)
    have hHN : H * N = 0 := by
      ext i t
      change (∑ j, a j * inc (c j t)) = 0
      simp only [hc]
      calc
        _ = readout ((∑ j, a j • u j) * v t) := by
          simp [Finset.sum_mul, smul_mul_assoc, smul_eq_mul]
        _ = 0 := by rw [ha, zero_mul, map_zero]
    have hI : N * N⁻¹ = 1 := by
      first | exact Matrix.mul_nonsing_inv N hunit | exact?
    have hH : H = 0 := by
      calc
        H = H * (N * N⁻¹) := by rw [hI, mul_one]
        _ = (H * N) * N⁻¹ := (mul_assoc _ _ _).symm
        _ = 0 := by rw [hHN, zero_mul]
    exact congrArg (fun G : Matrix J J K => G d d) hH
  exact hind.fintype_card_le_finrank

-- Only the readout values must specialize; the sites and weights may have poles.
-- Each tested product has total degree r: k positive and r-k negative factors.
theorem degree_r_border_probe_bound
    {R F K A : Type} [CommRing R] [Field F] [Field K]
    [CommRing A] [Algebra K A] [FiniteDimensional K A] {r k : ℕ}
    (sp : R →+* F) (inc : R →+* K) (hinj : Function.Injective inc)
    (z : Fin r → A) (readout : A →ₗ[K] K)
    (hexact : ∀ s t : Finset (Fin r), s.card = k → t.card = k →
      ∃ c : R, inc c = readout (pos s z * neg t z) ∧
        sp c = ∑ w : Fin r → Bool, pos s (fun i => if w i then (1 : F) else 0) *
          neg t (fun i => if w i then (1 : F) else 0)) :
    r.choose k ≤ Module.finrank K A := by
  classical
  let E := (Finset.univ : Finset (Fin r)).powersetCard k
  let u (s : ↥E) := pos s.val z
  let v (t : ↥E) := neg t.val z
  have h (s t : ↥E) : ∃ c : R, inc c = readout (u s * v t) ∧
      sp c = if s = t then 1 else 0 := by
    have hs : s.val.card = k := (Finset.mem_powersetCard.mp s.property).2
    have ht : t.val.card = k := (Finset.mem_powersetCard.mp t.property).2
    obtain ⟨c, hinc, hsp⟩ := hexact s.val t.val hs ht
    refine ⟨c, hinc, ?_⟩
    have heq : s.val = t.val ↔ s = t := ⟨Subtype.ext, congrArg Subtype.val⟩
    simpa only [heq] using hsp.trans (cube_entry F s.val t.val (hs.trans ht.symm))
  have bound := dimension_of_specialized_pairing sp inc hinj u v readout h
  simpa [E, Finset.card_powersetCard] using bound

end BorderCube
```
