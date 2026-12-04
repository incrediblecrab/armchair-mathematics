```lean
abbrev ShiftSeq (E : Type) [NormedAddCommGroup E] := ↥(lp (fun _ : ℕ => E) 2)

theorem shift_mem_iff {E : Type} [NormedAddCommGroup E] (v : ℕ → E) :
    Memℓp v 2 ↔ Summable (fun n => ‖v n‖ ^ 2) := by
  simpa using (memℓp_gen_iff (p := 2) (f := v) (by norm_num))

theorem shift_norm_sq {E : Type} [NormedAddCommGroup E] (v : ShiftSeq E) :
    ‖v‖ ^ 2 = ∑' n : ℕ, ‖v n‖ ^ 2 := by
  simpa using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v)

noncomputable def shiftForwardIso : ShiftSeq ℂ →ₗᵢ[ℂ] ShiftSeq ℂ := by
  let u (x : ShiftSeq ℂ) : ℕ → ℂ := fun n => Nat.casesOn n 0 (fun j => x j)
  have tail (x : ShiftSeq ℂ) : Summable (fun n : ℕ => ‖u x (n + 1)‖ ^ 2) :=
    (shift_mem_iff _).mp x.property
  have hs (x : ShiftSeq ℂ) : Summable (fun n : ℕ => ‖u x n‖ ^ 2) :=
    (summable_nat_add_iff 1).mp (tail x)
  let L : ShiftSeq ℂ →ₗ[ℂ] ShiftSeq ℂ :=
    { toFun := fun x => ⟨u x, (shift_mem_iff _).mpr (hs x)⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext n
        cases n with
        | zero => change (0 : ℂ) = 0 + 0; simp
        | succ n => rfl
      map_smul' := by
        intro a x
        apply Subtype.ext
        funext n
        cases n with
        | zero => change (0 : ℂ) = a • (0 : ℂ); simp
        | succ n => rfl }
  refine { toLinearMap := L, norm_map' := ?_ }
  intro x
  have he : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [shift_norm_sq (L x), shift_norm_sq x]
    change (∑' n, ‖u x n‖ ^ 2) = _
    rw [(hs x).tsum_eq_zero_add]
    change ‖(0 : ℂ)‖ ^ 2 + (∑' n : ℕ, ‖x n‖ ^ 2) = _
    simp
  nlinarith [norm_nonneg (L x), norm_nonneg x]

abbrev ShiftAmbient := ShiftSeq (ShiftSeq ℂ)

theorem shift_graph_atomless_region
    (B : ShiftAmbient →L[ℂ] ShiftAmbient) (hB : ∀ v n, B v n = v (n + 1)) :
    ∃ (M : Submodule ℂ ShiftAmbient) (hi : ∀ v ∈ M, B v ∈ M),
      IsClosed (M : Set ShiftAmbient) ∧ M ≠ ⊥ ∧ ‖B.restrict hi‖ ≤ 1 / 2 ∧
      ∀ K : Submodule ℂ ShiftAmbient, K ≤ M → IsClosed (K : Set ShiftAmbient) →
        K ≠ ⊥ → (∀ v ∈ K, B v ∈ K) →
        ∃ L : Submodule ℂ ShiftAmbient, L < K ∧ IsClosed (L : Set ShiftAmbient) ∧
          L ≠ ⊥ ∧ ∀ v ∈ L, B v ∈ L := by
  classical
  let S : ShiftSeq ℂ →L[ℂ] ShiftSeq ℂ := (1 / 2 : ℂ) • shiftForwardIso.toContinuousLinearMap
  have hs (x : ShiftSeq ℂ) : ‖S x‖ = (1 / 2 : ℝ) * ‖x‖ := by
    change ‖(1 / 2 : ℂ) • shiftForwardIso x‖ = _
    rw [norm_smul, shiftForwardIso.norm_map]
    norm_num [norm_div]
  have hzero (x : ShiftSeq ℂ) : S x 0 = 0 := by
    change (1 / 2 : ℂ) * 0 = 0
    exact mul_zero _
  have hsucc (x : ShiftSeq ℂ) (j : ℕ) : S x (j + 1) = (1 / 2 : ℂ) * x j := rfl
  let M : Submodule ℂ ShiftAmbient :=
    { carrier := {v | ∀ n : ℕ, v (n + 1) = S (v n)}
      zero_mem' := fun _ => (map_zero S).symm
      add_mem' := by
        intro x y hx hy n
        change x (n + 1) + y (n + 1) = S (x n + y n)
        rw [hx n, hy n, map_add]
      smul_mem' := by
        intro c x hx n
        change c • x (n + 1) = S (c • x n)
        rw [hx n, map_smul] }
  let ev (n : ℕ) := lp.evalCLM ℂ (fun _ : ℕ => ShiftSeq ℂ) 2 n
  have hclosed : IsClosed (M : Set ShiftAmbient) := by
    change IsClosed {v : ShiftAmbient | ∀ n : ℕ, ev (n + 1) v = S (ev n v)}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun n =>
      isClosed_eq (ev (n + 1)).continuous (S.continuous.comp (ev n).continuous)
  have hi : ∀ v ∈ M, B v ∈ M := by
    intro v hv n
    change B v (n + 1) = S (B v n)
    rw [hB, hB]
    exact hv (n + 1)
  have orbit (z : ShiftSeq ℂ) : ∃ v ∈ M, v 0 = z := by
    let a (n : ℕ) := ((S : ShiftSeq ℂ → ShiftSeq ℂ)^[n]) z
    have step (n : ℕ) : a (n + 1) = S (a n) := Function.iterate_succ_apply' _ _ _
    have hnorm (n : ℕ) : ‖a n‖ = (1 / 2 : ℝ) ^ n * ‖z‖ := by
      induction n with
      | zero => simp [a]
      | succ n ih => rw [step, hs, ih, pow_succ' (1 / 2 : ℝ) n]; ring
    have hg := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ) ^ 2)
      (by norm_num : (1 / 2 : ℝ) ^ 2 < 1)).mul_right (‖z‖ ^ 2)
    have ha : Summable (fun n => ‖a n‖ ^ 2) := by
      simpa only [hnorm, mul_pow, ← pow_mul, Nat.mul_comm] using hg
    exact ⟨⟨a, (shift_mem_iff _).mpr ha⟩, step, rfl⟩
  have hM : M ≠ ⊥ := by
    let z : ShiftSeq ℂ := lp.single 2 0 (1 : ℂ)
    obtain ⟨v, hv, he⟩ := orbit z
    intro hb
    rw [hb] at hv
    have hz : z = 0 := he.symm.trans (congrArg (fun y : ShiftAmbient => y 0)
      (show v = 0 from hv))
    have hh := congrArg norm hz
    simpa [z, lp.norm_single (by norm_num : (0 : ENNReal) < 2)] using hh
  have hb : ‖B.restrict hi‖ ≤ 1 / 2 := by
    apply (B.restrict hi).opNorm_le_bound (by norm_num)
    rintro ⟨v, hv⟩
    change ‖B v‖ ≤ (1 / 2 : ℝ) * ‖v‖
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have hsum := (shift_mem_iff _).mp v.property
    rw [shift_norm_sq (B v), mul_pow, shift_norm_sq v]
    have hrec : ∀ n : ℕ, v (n + 1) = S (v n) := hv
    simpa only [hB, hrec, hs, mul_pow] using
      (hsum.hasSum.mul_left ((1 / 2 : ℝ) ^ 2)).tsum_eq.le
  refine ⟨M, hi, hclosed, hM, hb, ?_⟩
  intro K hKM hKc hKn hKi
  have hex : ∃ j : ℕ, ∃ v ∈ K, v 0 j ≠ 0 := by
    by_contra! h
    apply hKn
    refine le_antisymm ?_ bot_le
    intro v hv
    have hrec : ∀ n : ℕ, v (n + 1) = S (v n) := hKM hv
    change v = 0
    apply Subtype.ext
    funext n
    change v n = 0
    induction n with
    | zero => exact Subtype.ext (funext fun j => h j v hv)
    | succ n ih => rw [hrec, ih, map_zero]
  let k := Nat.find hex
  obtain ⟨x, hx, hxk⟩ := Nat.find_spec hex
  let f := (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 k).comp (ev 0)
  let L := K ⊓ LinearMap.ker f.toLinearMap
  have goes (y : ShiftAmbient) (hy : y ∈ K) : B y ∈ L := by
    refine ⟨hKi y hy, ?_⟩
    change B y 0 k = 0
    have hrec : ∀ n : ℕ, y (n + 1) = S (y n) := hKM hy
    rw [hB, hrec]
    cases he : k with
    | zero => exact hzero _
    | succ j =>
      rw [hsucc]
      have hl : j < k := by omega
      have hh : y 0 j = 0 := by
        by_contra hn
        exact Nat.find_min hex hl ⟨y, hy, hn⟩
      rw [hh, mul_zero]
  refine ⟨L, lt_of_le_of_ne inf_le_left ?_, hKc.inter f.isClosed_ker, ?_,
    fun y hy => goes y hy.1⟩
  · intro he
    have hh : x ∈ L := he ▸ hx
    exact hxk hh.2
  · intro he
    have hh := goes x hx
    rw [he] at hh
    have ht := congrArg (fun y : ShiftAmbient => y 0 (k + 1)) (show B x = 0 from hh)
    change B x 0 (k + 1) = 0 at ht
    have hrec : ∀ n : ℕ, x (n + 1) = S (x n) := hKM hx
    rw [hB, hrec, hsucc] at ht
    exact (mul_ne_zero (by norm_num : (1 / 2 : ℂ) ≠ 0) hxk) ht
```
