REPORT:

**The final assembly compiles with \(k=5\), but neither `answer_P` nor `answer_notP` is proved.** I also proved `row_powers_span` and uniqueness of canonical maps for all \(a,b\), without finite dimensionality. The remaining obligations are **existence** of a canonical map, **`bounded_core_span`**, and **`shared_columns_mem_range`**.

The assembly uses \(s=(a-1)^2\) and \(D=a(a-1)+1\). If \(|S|\le s\), the verified inequality \(s+D(a-1)s\le a^5\) leaves at least \(D(a-1)s\) positions outside \(S\). Choosing one palette label at each such position partitions the complement into \(D\) fibers. At least one fiber has size \(\ge (a-1)s\ge(a-1)|S|\), exactly the hypothesis of `shared_columns_mem_range`. Thus every generator in `bounded_core_span` lies in the range, and `row_powers_span` makes the range the whole target.

**Verified Lean text — final assembly** (Turn 2, exit 0):

```lean
private theorem assembly_budget (a : ℕ) (ha : 2 ≤ a) :
    (a - 1)^2 + (a * (a - 1) + 1) * ((a - 1) * (a - 1)^2) ≤ a^5 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = n + 2 := ⟨a - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 by omega]
  ring_nf
  omega

private theorem assembly_fiber {b d q : ℕ} (S : Finset (Fin b))
    (f : Fin b → Fin (d + 1)) (h : S.card + (d + 1) * q ≤ b) :
    ∃ t : Fin (d + 1), q ≤ ((Finset.univ \ S).filter (fun j => f j = t)).card := by
  classical
  let T := Finset.univ \ S
  have hT : T.card = b - S.card := by
    dsimp [T]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  have hle : (d + 1) * q ≤ T.card := by
    rw [hT]
    omega
  have hsum : (∑ t : Fin (d + 1), (T.filter (fun j => f j = t)).card) = T.card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  by_contra! hsmall
  apply (Nat.not_lt_of_ge hle)
  calc
    T.card = ∑ t : Fin (d + 1), (T.filter (fun j => f j = t)).card := hsum.symm
    _ < ∑ _t : Fin (d + 1), q :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => hsmall t)
    _ = (d + 1) * q := by simp

theorem answer_P_of_blueprint
    (canonical_exists_unique : ∀ (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
      [FiniteDimensional ℂ V], ∃! μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V),
        IsCanonicalMap a b V μ)
    (row_powers_span : ∀ (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V],
      Submodule.span ℂ (Set.range (fun y : Fin a → V =>
        symMonomial a (SymPow b V) (fun i => symMonomial b V (fun _ => y i)))) = ⊤)
    (bounded_core_span : ∀ (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V],
      2 ≤ a → ∀ y : Fin a → V, ∃ L : Fin (a * (a - 1) + 1) → V,
        symMonomial a (SymPow b V) (fun i => symMonomial b V (fun _ => y i)) ∈
          Submodule.span ℂ {z : SymPow a (SymPow b V) |
            ∃ (w : Fin a → Fin b → V) (S : Finset (Fin b)),
              z = symMonomial a (SymPow b V) (fun i => symMonomial b V (w i)) ∧
              S.card ≤ (a - 1)^2 ∧
              ∀ j : Fin b, j ∉ S →
                ∃ t : Fin (a * (a - 1) + 1), ∀ i : Fin a, w i j = L t})
    (shared_columns_mem_range : ∀ (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
      [FiniteDimensional ℂ V], 2 ≤ a →
      ∀ μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V), IsCanonicalMap a b V μ →
      ∀ (w : Fin a → Fin b → V) (S C : Finset (Fin b)) (x : V), Disjoint S C →
        (∀ j : Fin b, j ∉ S → ∀ i i' : Fin a, w i j = w i' j) →
        (∀ j ∈ C, ∀ i : Fin a, w i j = x) → (a - 1) * S.card ≤ C.card →
        symMonomial a (SymPow b V) (fun i => symMonomial b V (w i)) ∈ LinearMap.range μ) :
    P.{u} := by
  classical
  refine ⟨5, ?_⟩
  intro V _ _ _ a b ha hb
  obtain ⟨μ, hμ, hUnique⟩ := canonical_exists_unique a b V
  refine ⟨μ, hμ, ?_, hUnique⟩
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← row_powers_span a b V]
  apply Submodule.span_le.mpr
  rintro _ ⟨y, rfl⟩
  obtain ⟨L, hL⟩ := bounded_core_span a b V ha y
  refine (Submodule.span_le.mpr ?_) hL
  rintro _ ⟨w, S, rfl, hS, hPalette⟩
  let f : Fin b → Fin (a * (a - 1) + 1) := fun j =>
    if hj : j ∉ S then Classical.choose (hPalette j hj) else 0
  have hf (j : Fin b) (hj : j ∉ S) (i : Fin a) : w i j = L (f j) := by
    simpa only [f, dif_pos hj] using Classical.choose_spec (hPalette j hj) i
  have hbudget : S.card + (a * (a - 1) + 1) * ((a - 1) * (a - 1)^2) ≤ b :=
    (Nat.add_le_add_right hS _).trans ((assembly_budget a ha).trans (by omega))
  obtain ⟨t, ht⟩ := assembly_fiber S f hbudget
  refine shared_columns_mem_range a b V ha μ hμ w S
    ((Finset.univ \ S).filter (fun j => f j = t)) (L t) ?_ ?_ ?_
    ((Nat.mul_le_mul_left _ hS).trans ht)
  · apply Finset.disjoint_left.mpr
    intro j hj hC
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hC).1).2 hj
  · intro j hj i i'
    exact (hf j hj i).trans (hf j hj i').symm
  · intro j hj i
    obtain ⟨hj₀, hjt⟩ := Finset.mem_filter.mp hj
    simpa only [hjt] using hf j (Finset.mem_sdiff.mp hj₀).2 i
```

**Verified Lean text — unconditional spanning and uniqueness** (Turn 5, exit 0). The polarization argument groups terms by their *exact* support. The sum over supports contained in \(T\) is the pure power of \(\sum_{j\in T}v_j\); subtracting the proper-support terms isolates support \(T\). At full support, every contributing endofunction of `Fin n` is a permutation, so the result is a nonzero scalar multiple of the desired monomial. This also handles \(n=0\).

```lean
private theorem raw_powers_force_products (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (P₀ : Submodule ℂ (SymmetricAlgebra ℂ V))
    (hp : ∀ y : V, symMonomialRaw n V (fun _ => y) ∈ P₀)
    (v : Fin n → V) : symMonomialRaw n V v ∈ P₀ := by
  classical
  let supp (f : Fin n → Fin n) := Finset.univ.image f
  let term (f : Fin n → Fin n) := symMonomialRaw n V (fun i => v (f i))
  let H (T : Finset (Fin n)) :=
    ∑ f : Fin n → Fin n, if supp f = T then term f else 0
  have hsupp (f : Fin n → Fin n) (T : Finset (Fin n)) :
      supp f ⊆ T ↔ ∀ i, f i ∈ T := by simp [supp, Finset.image_subset_iff]
  have hcum (T : Finset (Fin n)) :
      ∑ S ∈ T.powerset, H S = symMonomialRaw n V (fun _ => ∑ j ∈ T, v j) := by
    let z (j : Fin n) := if j ∈ T then SymmetricAlgebra.ι ℂ V (v j) else 0
    have hz : SymmetricAlgebra.ι ℂ V (∑ j ∈ T, v j) = ∑ j, z j := by
      rw [map_sum, ← Finset.sum_subset (s₁ := T) (s₂ := Finset.univ) (f := z)
        (Finset.subset_univ _) (by intro j _ hj; simp [z, hj])]
      exact Finset.sum_congr rfl (fun j hj => by simp [z, hj])
    change (∑ S ∈ T.powerset, ∑ f : Fin n → Fin n, if supp f = S then term f else 0) =
      ∏ _i : Fin n, SymmetricAlgebra.ι ℂ V (∑ j ∈ T, v j)
    rw [hz, Fintype.prod_sum (fun (_i j : Fin n) => z j), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    by_cases h : supp f ⊆ T
    · simp [Finset.mem_powerset, h, z, (hsupp f T).mp h, term, symMonomialRaw]
    · obtain ⟨i, hi⟩ : ∃ i, f i ∉ T := by simpa [hsupp] using h
      have hzero : (∏ i, z (f i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [z, hi])
      simp [Finset.mem_powerset, h, hzero]
  have hH (T : Finset (Fin n)) : H T ∈ P₀ := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      have hfull : (∑ S ∈ T.powerset, H S) ∈ P₀ := by rw [hcum]; apply hp
      have hrest : (∑ S ∈ T.powerset.erase T, H S) ∈ P₀ := by
        apply P₀.sum_mem
        intro S hS
        obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hS
        exact ih S (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hsub, hne⟩)
      have heq : H T = (∑ S ∈ T.powerset, H S) - ∑ S ∈ T.powerset.erase T, H S := by
        rw [← Finset.sum_erase_add _ H (show T ∈ T.powerset by simp)]
        abel
      exact heq.symm ▸ P₀.sub_mem hfull hrest
  let F := Finset.univ.filter (fun f : Fin n → Fin n => supp f = Finset.univ)
  have hid : (id : Fin n → Fin n) ∈ F := by simp [F, supp]
  have hc : (F.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr ⟨_, hid⟩)
  have ho : H Finset.univ = (F.card : ℂ) • symMonomialRaw n V v := by
    change (∑ f : Fin n → Fin n, if supp f = Finset.univ then term f else 0) = _
    rw [← Finset.sum_filter]
    change (∑ f ∈ F, term f) = _
    calc
      _ = ∑ _f ∈ F, symMonomialRaw n V v := by
        apply Finset.sum_congr rfl
        intro f hf
        have hsur : Function.Surjective f := by
          intro j
          have hj : j ∈ supp f := by rw [(Finset.mem_filter.mp hf).2]; exact Finset.mem_univ j
          obtain ⟨i, _, he⟩ := Finset.mem_image.mp hj
          exact ⟨i, he⟩
        exact (Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsur)).prod_comp
          (fun i => SymmetricAlgebra.ι ℂ V (v i))
      _ = _ := by simp [Algebra.smul_def]
  exact (P₀.smul_mem_iff hc).mp (ho ▸ hH Finset.univ)

private theorem monomials_force_top (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (Q : Submodule ℂ (SymPow n V)) (hq : ∀ v, symMonomial n V v ∈ Q) : Q = ⊤ := by
  have hp : symPowSubmodule n V ≤ Q.map (symPowSubmodule n V).subtype :=
    Submodule.span_le.mpr (by
      rintro _ ⟨v, rfl⟩
      exact ⟨symMonomial n V v, hq v, rfl⟩)
  apply top_unique
  intro x _
  obtain ⟨y, hy, he⟩ := hp x.property
  exact (Subtype.ext he : y = x) ▸ hy

private theorem powers_force_top (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (Q : Submodule ℂ (SymPow n V))
    (hq : ∀ y : V, symMonomial n V (fun _ => y) ∈ Q) : Q = ⊤ := by
  apply monomials_force_top
  intro v
  obtain ⟨z, hz, he⟩ := raw_powers_force_products n V (Q.map (symPowSubmodule n V).subtype)
    (fun y => ⟨symMonomial n V (fun _ => y), hq y, rfl⟩) v
  exact (Subtype.ext he : z = symMonomial n V v) ▸ hz

private noncomputable def assembly_monomialML (n : ℕ) (V : Type u)
    [AddCommGroup V] [Module ℂ V] :
    MultilinearMap ℂ (fun _ : Fin n => V) (SymPow n V) :=
  (((MultilinearMap.mkPiAlgebra ℂ (Fin n) (SymmetricAlgebra ℂ V)).compLinearMap
    (fun _ => SymmetricAlgebra.ι ℂ V))).codRestrict (symPowSubmodule n V)
    (fun v => (symMonomial n V v).property)

private theorem assembly_multilinear_mem {n : ℕ} {W U : Type*}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    (M : MultilinearMap ℂ (fun _ : Fin n => W) U) (s : Set W)
    (hs : Submodule.span ℂ s = ⊤) (Q : Submodule ℂ U)
    (hq : ∀ w : Fin n → W, (∀ i, w i ∈ s) → M w ∈ Q) : ∀ w, M w ∈ Q := by
  classical
  have aux (T : Finset (Fin n)) :
      ∀ w : Fin n → W, (∀ i, i ∉ T → w i ∈ s) → M w ∈ Q := by
    induction T using Finset.induction_on with
    | empty =>
      intro w hw
      exact hq w (fun i => hw i (by simp))
    | @insert j T hj ih =>
      intro w hw
      let g := M.toLinearMap w j
      have hh : Submodule.span ℂ s ≤ Q.comap g := by
        apply Submodule.span_le.mpr
        intro x hx
        change M (Function.update w j x) ∈ Q
        apply ih
        intro i hi
        by_cases hij : i = j
        · subst i
          simpa using hx
        · rw [Function.update_of_ne hij]
          exact hw i (by simp [hij, hi])
      rw [hs] at hh
      have h : M (Function.update w j (w j)) ∈ Q :=
        hh (show w j ∈ (⊤ : Submodule ℂ W) from trivial)
      rwa [Function.update_eq_self] at h
  exact fun w => aux Finset.univ w (by simp)

theorem row_powers_span (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    Submodule.span ℂ (Set.range (fun y : Fin a → V =>
      symMonomial a (SymPow b V) (fun i => symMonomial b V (fun _ => y i)))) = ⊤ := by
  classical
  let s : Set (SymPow b V) := Set.range (fun y : V => symMonomial b V (fun _ => y))
  have hs : Submodule.span ℂ s = ⊤ :=
    powers_force_top b V _ (fun y => Submodule.subset_span ⟨y, rfl⟩)
  refine monomials_force_top a (SymPow b V) _ ?_
  apply assembly_multilinear_mem (assembly_monomialML a (SymPow b V)) s hs _
  intro w hw
  change ∀ i, ∃ y : V, symMonomial b V (fun _ => y) = w i at hw
  choose y hy using hw
  apply Submodule.subset_span
  exact ⟨y, congrArg (symMonomial a (SymPow b V)) (funext hy)⟩

theorem canonical_maps_equal (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (μ ν : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V))
    (hμ : IsCanonicalMap a b V μ) (hν : IsCanonicalMap a b V ν) : μ = ν := by
  classical
  let Q := LinearMap.ker (μ - ν)
  have heq : Q = ⊤ := by
    refine monomials_force_top b (SymPow a V) Q ?_
    let s := Set.range (symMonomial a V)
    have hs : Submodule.span ℂ s = ⊤ :=
      monomials_force_top a V _ (fun v => Submodule.subset_span ⟨v, rfl⟩)
    apply assembly_multilinear_mem (assembly_monomialML b (SymPow a V)) s hs Q
    intro w hw
    change ∀ j, ∃ v : Fin a → V, symMonomial a V v = w j at hw
    choose v hv using hw
    change (μ - ν) (symMonomial b (SymPow a V) w) = 0
    rw [← funext hv]
    exact sub_eq_zero.mpr ((hμ v).trans (hν v).symm)
  apply LinearMap.ext
  intro x
  have hx : x ∈ Q := by rw [heq]; trivial
  exact sub_eq_zero.mp (show μ x - ν x = 0 from hx)
```

**Where existence stopped.** Turn 7’s `assembly_permanent_lift` elaborated without errors: the unnormalized permanent of \(a\) linear maps into a commutative complex algebra descends to a linear map on `SymPow a V`. The subsequent tensor-product construction of `assembly_canonical_exists` did **not** compile. In `Finset.prod_eq_single`, Lean inferred the product family as `fun k => ins i (v j ((σ j) i)) k` instead of `fun k => ins k (v j ((σ j) k)) i`. Only the latter has all off-diagonal factors equal to one. Giving that family explicitly is a local, untested repair. Even if it succeeds, the two structural surjectivity lemmas remain unproved; the verified assembly establishes that their stated bounds suffice, not that those bounds hold.
