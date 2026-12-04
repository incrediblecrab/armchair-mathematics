```lean
section
variable {K V : Type} [Field K]

noncomputable def bpCoord (K : Type) [Field K] (s : Finset V) : Ideal (MvPolynomial V K) :=
  Ideal.span (X '' (s : Set V))

noncomputable def bpKill (K : Type) [Field K] (s : Finset V) :
    MvPolynomial V K →ₐ[K] MvPolynomial V K := by
  classical
  exact aeval (fun v => if v ∈ s then 0 else X v)

theorem bpCoord_eq_ker (s : Finset V) :
    bpCoord K s = RingHom.ker (bpKill K s).toRingHom := by
  classical
  let q := Ideal.Quotient.mkₐ K (bpCoord K s)
  have he : q.comp (bpKill K s) = q := by
    ext1 v
    by_cases hv : v ∈ s
    · have hq : q (X v) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span ⟨v, hv, rfl⟩)
      simp [bpKill, hv, hq]
    · simp [bpKill, hv]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change bpKill K s (X v) = 0
    simpa [bpKill] using hv
  · intro p hp
    change bpKill K s p = 0 at hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [← he, AlgHom.comp_apply, hp, map_zero]

theorem bpCoord_height [Fintype V] (s : Finset V) :
    (s.card : ℕ∞) ≤ (bpCoord K s).height := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    letI : (bpCoord K s).IsPrime := by rw [bpCoord_eq_ker]; apply RingHom.ker_isPrime
    letI : (bpCoord K (insert v s)).IsPrime := by rw [bpCoord_eq_ker]; apply RingHom.ker_isPrime
    have hlt : bpCoord K s < bpCoord K (insert v s) := by
      apply lt_of_le_of_ne
      · exact Ideal.span_mono (Set.image_mono (by intro x hx; exact Finset.mem_insert_of_mem hx))
      · intro he
        have hx : X v ∈ bpCoord K (insert v s) :=
          Ideal.subset_span ⟨v, Finset.mem_insert_self _ _, rfl⟩
        rw [← he, bpCoord_eq_ker] at hx
        change bpKill K s (X v) = 0 at hx
        simp [bpKill, hv] at hx
    rw [Finset.card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
    exact (add_le_add ih (le_refl (1 : ℕ∞))).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

noncomputable def bpTerm (K : Type) [Field K] {h : ℕ} (i : Fin h) :
    MvPolynomial (Fin h × Fin 4) K :=
  X (i, 0) * X (i, 1) * X (i, 2) * X (i, 3)

noncomputable def bpQuart (K : Type) [Field K] (h : ℕ) :
    MvPolynomial (Fin h × Fin 4) K := ∑ i, bpTerm K i

theorem bpQuart_deriv {h : ℕ} (i : Fin h) (j : Fin 4) :
    pderiv (i,j) (bpQuart K h) = pderiv (i,j) (bpTerm K i) := by
  classical
  rw [bpQuart, map_sum]
  apply Finset.sum_eq_single i
  · intro k _ hk
    simp [bpTerm, pderiv_mul, pderiv_X, Pi.single_apply, hk, Ne.symm hk]
  · simp

theorem bpQuart_two {h : ℕ} (p : Ideal (MvPolynomial (Fin h × Fin 4) K))
    (hp : p.IsPrime) (hg : ∀ i j, pderiv (i,j) (bpQuart K h) ∈ p) (i : Fin h) :
    ∃ a b : Fin 4, a ≠ b ∧ X (i,a) ∈ p ∧ X (i,b) ∈ p := by
  classical
  have hex (j : Fin 4) : ∃ k : Fin 4, k ≠ j ∧ X (i,k) ∈ p := by
    have hh := hg i j
    rw [bpQuart_deriv] at hh
    fin_cases j <;>
      simp +decide [bpTerm, pderiv_mul, pderiv_X, Pi.single_apply,
        hp.mul_mem_iff_mem_or_mem, or_assoc] at hh <;>
      rcases hh with ha | ha | ha <;>
      first | exact ⟨0, by decide, ha⟩ | exact ⟨1, by decide, ha⟩
            | exact ⟨2, by decide, ha⟩ | exact ⟨3, by decide, ha⟩
  obtain ⟨a, _, ha⟩ := hex 0
  obtain ⟨b, hba, hb⟩ := hex a
  exact ⟨a, b, Ne.symm hba, ha, hb⟩

theorem bpQuart_height {h : ℕ} (p : Ideal (MvPolynomial (Fin h × Fin 4) K))
    (hp : p.IsPrime) (hg : ∀ i j, pderiv (i,j) (bpQuart K h) ∈ p) :
    ((h * 2 : ℕ) : ℕ∞) ≤ p.height := by
  classical
  choose a b hab ha hb using bpQuart_two p hp hg
  let f (z : Fin h × Bool) : Fin h × Fin 4 := (z.1, if z.2 then a z.1 else b z.1)
  have hf : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    have hij : i = j := congrArg Prod.fst he
    subst j
    have hs := congrArg Prod.snd he
    cases u <;> cases v <;> first | rfl | simp [f, hab i, Ne.symm (hab i)] at hs
  let s := Finset.univ.image f
  have hc : s.card = h * 2 := by simp [s, Finset.card_image_of_injective _ hf]
  have hle : bpCoord K s ≤ p := by
    apply Ideal.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨⟨i,t⟩, _, rfl⟩ := Finset.mem_image.mp (show v ∈ Finset.univ.image f from hv)
    cases t
    · exact hb i
    · exact ha i
  rw [← hc]
  exact (bpCoord_height (K := K) s).trans (Ideal.height_mono hle)

theorem bpQuart_product_lb {h t : ℕ}
    (u w : Fin t → MvPolynomial (Fin h × Fin 4) K)
    (hu : ∀ k, constantCoeff (u k) = 0) (hw : ∀ k, constantCoeff (w k) = 0)
    (he : bpQuart K h = ∑ k, u k * w k) : h ≤ t := by
  classical
  let g (z : Fin t × Bool) := if z.2 then u z.1 else w z.1
  let s := Finset.univ.image g
  let I : Ideal (MvPolynomial (Fin h × Fin 4) K) := Ideal.span (s : Set _)
  have hm (k : Fin t) (b : Bool) : g (k,b) ∈ I :=
    Ideal.subset_span (show g (k,b) ∈ s from Finset.mem_image.mpr ⟨(k,b), Finset.mem_univ _, rfl⟩)
  let c := (constantCoeff : MvPolynomial (Fin h × Fin 4) K →+* K)
  have hle : I ≤ RingHom.ker c := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨⟨k,b⟩, _, rfl⟩ := Finset.mem_image.mp (show x ∈ Finset.univ.image g from hx)
    cases b
    · exact hw k
    · exact hu k
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top (RingHom.ker_isPrime c).ne_top hle
  obtain ⟨⟨p,hp⟩⟩ := Ideal.nonempty_minimalPrimes hI
  have hpP : p.IsPrime := hp.1.1
  have hIp : I ≤ p := hp.1.2
  have hgrad (i : Fin h) (j : Fin 4) : pderiv (i,j) (bpQuart K h) ∈ p := by
    rw [he, map_sum]
    apply p.sum_mem
    intro k _
    rw [pderiv_mul]
    exact p.add_mem (p.mul_mem_left _ (hIp (hm k false))) (p.mul_mem_right _ (hIp (hm k true)))
  have hub : p.height ≤ (s.card : ℕ∞) := by
    simpa using Ideal.height_le_card_of_mem_minimalPrimes_span s.finite_toSet hp
  have hc : h * 2 ≤ s.card := ENat.coe_le_coe.mp ((bpQuart_height p hpP hgrad).trans hub)
  have hs : s.card ≤ t * 2 := by
    calc
      _ ≤ (Finset.univ : Finset (Fin t × Bool)).card := Finset.card_image_le
      _ = _ := by simp
  omega
end
```
