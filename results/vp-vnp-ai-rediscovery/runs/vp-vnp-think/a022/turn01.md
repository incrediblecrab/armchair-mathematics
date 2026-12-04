```lean
/-- A cut for unrestricted shared circuits, without a degree bound on intermediate
gates. At output degree `3*m`, this gives at most `s*m` products with both
factor degrees between `m` and `2*m`. The left factors are shared across all
output degrees and all choices of the cut. -/
theorem computes_middle_degree_cut {R V : Type} [CommSemiring R]
    {p : MvPolynomial V R} {s : ℕ} (hp : Computes p s) :
    let scale : MvPolynomial V R →+* Polynomial (MvPolynomial V R) :=
      MvPolynomial.eval₂Hom
        (Polynomial.C.comp (MvPolynomial.C : R →+* MvPolynomial V R))
        (fun v => Polynomial.C (MvPolynomial.X v) * Polynomial.X)
    ∃ a : Fin s → ℕ → MvPolynomial V R,
      (∀ i j, (a i j).IsHomogeneous j) ∧
      ∀ m d : ℕ, 0 < m → m < d →
        ∃ b : Fin s × Fin m → MvPolynomial V R,
          (∀ t, (b t).IsHomogeneous (d - (m + 1 + t.2.val)) ∧
            (d < m + 1 + t.2.val → b t = 0)) ∧
          (scale p).coeff d =
            ∑ t : Fin s × Fin m, a t.1 (m + 1 + t.2.val) * b t := by
  classical
  let L : MvPolynomial V R →+* Polynomial (MvPolynomial V R) :=
    MvPolynomial.eval₂Hom
      (Polynomial.C.comp (MvPolynomial.C : R →+* MvPolynomial V R))
      (fun v => Polynomial.C (MvPolynomial.X v) * Polynomial.X)
  let H (j : ℕ) : AddSubmonoid (MvPolynomial V R) :=
    { carrier := {q | q.IsHomogeneous j}
      zero_mem' := by
        change (0 : MvPolynomial V R).IsHomogeneous j
        exact?
      add_mem' := by
        intro x y hx hy
        change x.IsHomogeneous j at hx
        change y.IsHomogeneous j at hy
        exact hx.add hy }
  have oneH : (1 : MvPolynomial V R) ∈ H 0 := by
    change (1 : MvPolynomial V R).IsHomogeneous 0
    exact?
  have mulH {i j : ℕ} {x y : MvPolynomial V R}
      (hx : x ∈ H i) (hy : y ∈ H j) : x * y ∈ H (i + j) := by
    change x.IsHomogeneous i at hx
    change y.IsHomogeneous j at hy
    exact hx.mul hy
  have varC (v : V) (j : ℕ) :
      (L (X v)).coeff j = if j = 1 then X v else 0 := by
    have h : L (X v) = Polynomial.C (X v) * Polynomial.X := by simp [L]
    rw [h, Polynomial.coeff_C_mul, Polynomial.coeff_X]
    by_cases hj : j = 1
    · subst j
      simp
    · simp [hj, Ne.symm hj]
  have litC (c : R) (j : ℕ) :
      (L (C c)).coeff j = if j = 0 then C c else 0 := by
    by_cases hj : j = 0
    · subst j
      simp [L]
    · simp [L, Polynomial.coeff_C, hj, Ne.symm hj]
  obtain ⟨l, hl, o, ho, hout⟩ := hp
  have graded : ∀ k, k < s → ∀ j, (L (l k)).coeff j ∈ H j := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk j
      rcases hl k hk with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, t, ht, ha⟩ |
        ⟨i, hi, t, ht, hm⟩
      · by_cases hj : j = 1
        · subst j
          rw [hv, varC, if_pos rfl]
          change (X v : MvPolynomial V R).IsHomogeneous 1
          exact?
        · rw [hv, varC, if_neg hj]
          exact (H j).zero_mem
      · by_cases hj : j = 0
        · subst j
          rw [hc, litC, if_pos rfl]
          change (C c : MvPolynomial V R).IsHomogeneous 0
          exact?
        · rw [hc, litC, if_neg hj]
          exact (H j).zero_mem
      · rw [ha, map_add, Polynomial.coeff_add]
        exact (H j).add_mem (ih i hi (by omega) j) (ih t ht (by omega) j)
      · rw [hm, map_mul, Polynomial.coeff_mul]
        apply (H j).sum_mem
        intro z hz
        have he : z.1 + z.2 = j := Finset.mem_antidiagonal.mp hz
        rw [← he]
        exact mulH (ih i hi (by omega) z.1) (ih t ht (by omega) z.2)
  let a (i : Fin s) (j : ℕ) := (L (l i.val)).coeff j
  refine ⟨a, fun i j => graded i.val i.isLt j, ?_⟩
  intro m d hm hd
  let w (t : Fin s × Fin m) : ℕ := m + 1 + t.2.val
  let S (e : ℕ) : AddSubmonoid (MvPolynomial V R) :=
    { carrier := {x | ∃ b : Fin s × Fin m → MvPolynomial V R,
          (∀ t, b t ∈ H (e - w t) ∧ (e < w t → b t = 0)) ∧
          x = ∑ t, a t.1 (w t) * b t}
      zero_mem' := ⟨fun _ => 0, fun t => ⟨(H _).zero_mem, fun _ => rfl⟩, by simp⟩
      add_mem' := by
        rintro x y ⟨b, hb, hx⟩ ⟨c, hc, hy⟩
        refine ⟨fun t => b t + c t, fun t => ⟨(H _).add_mem (hb t).1 (hc t).1, ?_⟩, ?_⟩
        · intro h
          simp only [(hb t).2 h, (hc t).2 h, add_zero]
        · simp only [hx, hy, mul_add, Finset.sum_add_distrib] }
  have mulS {i j : ℕ} {x y : MvPolynomial V R}
      (hx : x ∈ S i) (hy : y ∈ H j) : x * y ∈ S (i + j) := by
    obtain ⟨b, hb, he⟩ := hx
    refine ⟨fun t => b t * y, ?_, ?_⟩
    · intro t
      by_cases hw : w t ≤ i
      · have hij : i + j - w t = i - w t + j := by omega
        refine ⟨?_, ?_⟩
        · rw [hij]
          exact mulH (hb t).1 hy
        · intro h
          omega
      · have hz := (hb t).2 (by omega : i < w t)
        simp only [hz, zero_mul]
        exact ⟨(H _).zero_mem, fun _ => rfl⟩
    · simp only [he, Finset.sum_mul, mul_assoc]
  have cut : ∀ k, k < s → ∀ e, m < e → (L (l k)).coeff e ∈ S e := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk e hme
      by_cases he : e ≤ m + m
      · let u : Fin s × Fin m := (⟨k, hk⟩, ⟨e - (m + 1), by omega⟩)
        have hw : w u = e := by dsimp [w, u]; omega
        refine ⟨fun t => if t = u then 1 else 0, ?_, ?_⟩
        · intro t
          by_cases ht : t = u
          · subst t
            constructor
            · simpa only [if_pos rfl, hw, Nat.sub_self] using oneH
            · intro hbad
              omega
          · exact ⟨by simpa only [if_neg ht] using (H (e - w t)).zero_mem,
              fun _ => if_neg ht⟩
        · calc
            (L (l k)).coeff e = a u.1 (w u) := by
              change (L (l k)).coeff e = (L (l k)).coeff (w u)
              rw [hw]
            _ = ∑ t : Fin s × Fin m, a t.1 (w t) * (if t = u then 1 else 0) := by
              simp [mul_ite]
      · rcases hl k hk with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, t, ht, ha⟩ |
          ⟨i, hi, t, ht, hmul⟩
        · rw [hv, varC, if_neg (by omega : e ≠ 1)]
          exact (S e).zero_mem
        · rw [hc, litC, if_neg (by omega : e ≠ 0)]
          exact (S e).zero_mem
        · rw [ha, map_add, Polynomial.coeff_add]
          exact (S e).add_mem (ih i hi (by omega) e hme) (ih t ht (by omega) e hme)
        · rw [hmul, map_mul, Polynomial.coeff_mul]
          apply (S e).sum_mem
          intro z hz
          have hdeg : z.1 + z.2 = e := Finset.mem_antidiagonal.mp hz
          rw [← hdeg]
          by_cases hleft : m < z.1
          · exact mulS (ih i hi (by omega) z.1 hleft) (graded t (by omega) z.2)
          · have hright : m < z.2 := by omega
            rw [Nat.add_comm z.1 z.2, mul_comm]
            exact mulS (ih t ht (by omega) z.2 hright) (graded i (by omega) z.1)
  have h := cut o ho d hd
  rw [hout] at h
  exact h
```
