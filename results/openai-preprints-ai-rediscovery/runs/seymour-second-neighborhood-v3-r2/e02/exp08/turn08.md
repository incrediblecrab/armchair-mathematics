REPORT:

Neither `answer_P` nor `answer_notP` was proved. The pooling test did establish a general result in Lean: **if every single-vertex deletion has a nonzero certificate, then any fixed choice of one such certificate per deletion can be pooled if and only if the original graph has a standalone certificate.** There is no need to optimize the choice of deletion certificates. Under this hypothesis, an infeasible pooling instance would give a counterexample to `P`, possibly on a blow-up rather than on the template itself.

**Exact computations.** All 76 strongly connected five-vertex templates passed. For arc counts \(5,6,7,8,9,10\), the respective numbers passing were \(1,5,18,27,19,6\). The LP allowed zero contributions from deletions. Every feasible solution was converted to a nonzero nonnegative integer vector and checked against every deletion inequality and every restored-column inequality in integer arithmetic. Division by total mass then gives the required rational solution of mass one.

At seven vertices, exhaustive enumeration recovered all eight strongly connected templates having no standalone certificate with entries in \(\{0,1,2,3,4\}\). **All eight passed the same exact pooling check**, so this includes the template previously reported with a maximum-entry-29 witness; its old labeling was not needed. In fact, 29 is unnecessary. Here are the checked standalone witnesses, with graph key \(\sum_{i\to j}2^{7i+j}\) for vertices numbered from zero:

| Graph key | Standalone certificate |
|---:|:---|
| 68299747134482 | `(1,5,1,3,7,3,5)` |
| 68299749214872 | `(7,1,1,5,9,5,7)` |
| 68438230190610 | `(1,5,3,3,7,5,1)` |
| 130233648996528 | `(7,3,1,1,1,7,3)` |
| 134252996724420 | `(3,1,5,1,1,5,3)` |
| 272783341274304 | `(5,1,1,1,1,1,5)` |
| 272928900269760 | `(5,1,1,1,1,1,5)` |
| 273677235179712 | `(9,3,1,1,1,3,9)` |

Thus maximum entry **at most 9** suffices for every strongly connected seven-vertex template. This is a computational bound, not a Lean theorem; it does not depend on accepting the optimizer’s claim of optimality.

**Why pooling works on every certified case.** Write \(M\) for the first-minus-second neighborhood matrix, \(Y\) for the matrix of padded deletion certificates, and \(D=YM\). For \(j\ne z\), restoring \(z\) preserves the old first-neighbor entries in column \(j\) and can only add second neighbors among retained vertices. The padded entry \(Y_{zz}\) is zero. Consequently \(D_{zj}\le0\) off the diagonal.

Suppose no nonzero \(x\ge0\) satisfies \(x^\mathsf{T}D\le0\). For each \(i\), start with the row \(e_i^\mathsf{T}D\). More generally, if \(x\ge0\), \(x_i>0\), and \(x^\mathsf{T}D\) is nonpositive away from \(i\), its \(i\)-entry must be positive, or \(x\) would be a pool. Eliminate columns one at a time, keeping such a row for each \(i\). To eliminate column \(p\) in row \(i\ne p\), let \(d>0\) be the current pivot row’s \(p\)-entry and \(t\ge0\) the negative of row \(i\)’s \(p\)-entry. Replace row \(i\) by \(d\) times itself plus \(t\) times the pivot row. Its \(p\)-entry is now zero, previous off-diagonal zeros are preserved, and its coefficient at \(i\) in the row combination remains positive. Thus its diagonal residual is still positive. After all eliminations, scale the resulting rows by their positive diagonal entries. This gives \(C\ge0\) with \(CD=I\).

Hence \(A=CY\ge0\) satisfies \(AM=I\), and, since \(M\) is square, \(MA=I\). A standalone certificate \(v\) is now impossible: \(v^\mathsf{T}=(v^\mathsf{T}M)A\le0\), contrary to its positive entry. Conversely, a successful pool produces the standalone certificate \(x^\mathsf{T}Y\); this has a positive entry because some \(x_z>0\) and row \(z\) of \(Y\) has a positive entry. These are the two directions of the compiled `pool_fixed_deletions_iff`.

The inverse gives more than absence of a certificate. Put \(w=A\mathbf1\). Every row of \(A\) is nonnegative and nonzero by \(AM=I\), so \(w>0\); also \(Mw=\mathbf1\). Clearing denominators gives positive integer fiber sizes \(u_i\) and an integer \(d>0\) with \(Mu=d\mathbf1\). In the independent blow-up with these fiber sizes, **every vertex has first-minus-second gap exactly \(d\)**. This implication to `¬ P` compiled as `pool_inverse_forces_notP`.

**What remains.** Mathematically, if a graph is an unweighted counterexample, then \(M\mathbf1>0\), so it has no standalone certificate: multiplying by a certificate on the left would make the total both positive and nonpositive. Choose a smallest nonempty induced subgraph without a certificate. It is not a singleton, since the singleton matrix is zero. Every deletion therefore has a nonzero certificate, but none of their pools can succeed. The elimination argument gives a nonnegative inverse for this induced subgraph’s matrix. Together with the blow-up construction, this identifies the unresolved obstruction precisely: **does any nonempty oriented template have a first-minus-second matrix with an entrywise nonnegative inverse?** The attempted Lean formalization of the induced-subgraph induction did **not** compile: `Nat.strong_induction_on` expected an alternative named `ind`, not `h`, and the remainder of that induction was not checked. Searching for pooling failure on templates with known standalone certificates and certified deletions is a dead end; the compiled equivalence rules it out. No inverse obstruction was found or ruled out in general.

**Compiled Lean text.** The following are the successful Turn 5 and Turn 6 submissions, with their duplicate `poolingMatrix` definition included only once. They use the supplied verified library inside `namespace Problem`.

```lean
open scoped Matrix

private theorem pool_left_inverse {I : Type} [Fintype I] [DecidableEq I]
    (D : Matrix I I ℚ) (hoff : ∀ i j, j ≠ i → D i j ≤ 0)
    (hn : ¬ ∃ x : I → ℚ, (∀ k, 0 ≤ x k) ∧ (∃ k, 0 < x k) ∧
        ∀ j, (∑ k, x k * D k j) ≤ 0) :
    ∃ C : Matrix I I ℚ, (∀ i j, 0 ≤ C i j) ∧ C * D = 1 := by
  classical
  let R (x : I → ℚ) (j : I) := ∑ k, x k * D k j
  have pos (i : I) (x : I → ℚ) (hx : ∀ k, 0 ≤ x k) (hi : 0 < x i)
      (ho : ∀ j, j ≠ i → R x j ≤ 0) : 0 < R x i := by
    by_contra! h
    apply hn
    refine ⟨x, hx, ⟨i, hi⟩, fun j => ?_⟩
    by_cases e : j = i
    · subst j
      exact h
    · exact ho j e
  have elim (s : Finset I) : ∀ i : I, ∃ x : I → ℚ,
      (∀ k, 0 ≤ x k) ∧ 0 < x i ∧ (∀ j, j ≠ i → R x j ≤ 0) ∧
      ∀ j ∈ s, j ≠ i → R x j = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro i
      refine ⟨fun k => if k = i then 1 else 0, ?_, by simp, ?_, by simp⟩
      · intro k
        by_cases e : k = i <;> simp [e]
      · intro j h
        simpa [R, ite_mul] using hoff i j h
    | @insert p s hp ih =>
      intro i
      obtain ⟨u, hu, hup, huo, huz⟩ := ih p
      by_cases e : i = p
      · subst i
        refine ⟨u, hu, hup, huo, ?_⟩
        intro j hj hne
        exact huz j ((Finset.mem_insert.mp hj).resolve_left hne) hne
      · obtain ⟨x, hx, hxi, hxo, hxz⟩ := ih i
        let d := R u p
        let t := -R x p
        have hd : 0 < d := pos p u hu hup huo
        have ht : 0 ≤ t := neg_nonneg.mpr (hxo p (Ne.symm e))
        let w (k : I) := d * x k + t * u k
        have hw (j : I) : R w j = d * R x j + t * R u j := by
          simp only [w, R, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
        have hwp : R w p = 0 := by
          rw [hw]
          dsimp [t, d]
          ring
        refine ⟨w, fun k => add_nonneg (mul_nonneg hd.le (hx k))
          (mul_nonneg ht (hu k)), add_pos_of_pos_of_nonneg (mul_pos hd hxi)
          (mul_nonneg ht (hu i)), ?_, ?_⟩
        · intro j hji
          by_cases ej : j = p
          · subst j
            exact hwp.le
          · rw [hw]
            exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hd.le (hxo j hji))
              (mul_nonpos_of_nonneg_of_nonpos ht (huo j ej))
        · intro j hj hji
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hwp
          · have hjp : j ≠ p := fun h => hp (h ▸ hj)
            rw [hw, hxz j hj hji, huz j hj hjp]
            ring
  choose x hx hi ho hz using elim Finset.univ
  have hd (i : I) := pos i (x i) (hx i) (hi i) (ho i)
  let C : Matrix I I ℚ := fun i k => (R (x i) i)⁻¹ * x i k
  refine ⟨C, fun i k => mul_nonneg (inv_nonneg.mpr (hd i).le) (hx i k), ?_⟩
  ext i j
  calc
    (C * D) i j = (R (x i) i)⁻¹ * R (x i) j := by
      change (∑ k, ((R (x i) i)⁻¹ * x i k) * D k j) =
        (R (x i) i)⁻¹ * ∑ k, x i k * D k j
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    _ = (1 : Matrix I I ℚ) i j := by
      by_cases h : i = j
      · subst j
        simp [(hd i).ne']
      · simp [h, hz i j (Finset.mem_univ _) (Ne.symm h)]

theorem pool_inverse_of_failure {I : Type} [Fintype I] [DecidableEq I]
    (M Y : Matrix I I ℚ) (hY : ∀ i j, 0 ≤ Y i j)
    (hoff : ∀ i j, j ≠ i → (Y * M) i j ≤ 0)
    (hn : ¬ ∃ x : I → ℚ, (∀ k, 0 ≤ x k) ∧ (∃ k, 0 < x k) ∧
        ∀ j, (∑ k, x k * (Y * M) k j) ≤ 0) :
    ∃ A : Matrix I I ℚ, (∀ i j, 0 ≤ A i j) ∧ A * M = 1 ∧ M * A = 1 := by
  obtain ⟨C, hC, hCD⟩ := pool_left_inverse (Y * M) hoff hn
  have hleft : (C * Y) * M = 1 := by rw [Matrix.mul_assoc, hCD]
  exact ⟨C * Y, fun i j => Finset.sum_nonneg fun k _ =>
    mul_nonneg (hC i k) (hY k j), hleft, mul_eq_one_comm.mp hleft⟩

theorem pool_of_standalone_certificate {I : Type} [Fintype I] [DecidableEq I]
    (M Y : Matrix I I ℚ) (hY : ∀ i j, 0 ≤ Y i j)
    (hoff : ∀ i j, j ≠ i → (Y * M) i j ≤ 0)
    (v : I → ℚ) (hv : ∃ i, 0 < v i)
    (hc : ∀ j, (∑ k, v k * M k j) ≤ 0) :
    ∃ x : I → ℚ, (∀ k, 0 ≤ x k) ∧ (∃ k, 0 < x k) ∧
        ∀ j, (∑ k, x k * (Y * M) k j) ≤ 0 := by
  classical
  by_contra hn
  obtain ⟨A, hA, _, hright⟩ := pool_inverse_of_failure M Y hY hoff hn
  let W : Matrix Unit I ℚ := fun _ j => v j
  have he : (W * M) * A = W := by
    rw [Matrix.mul_assoc, hright, Matrix.mul_one]
  obtain ⟨i, hi⟩ := hv
  have hle : ((W * M) * A) () i ≤ 0 :=
    Finset.sum_nonpos fun k _ => mul_nonpos_of_nonpos_of_nonneg (hc k) (hA k i)
  rw [he] at hle
  exact (not_lt_of_ge hle) hi

noncomputable def poolingMatrix {V : Type} [Fintype V]
    (r : V → V → Prop) : Matrix V V ℚ := by
  classical
  exact fun i j => if r i j then 1 else if j ∈ secondNeighbors r i then -1 else 0

def poolingDelete {V : Type} (r : V → V → Prop) (z i j : V) : Prop :=
  i ≠ z ∧ j ≠ z ∧ r i j

theorem pool_deletion_offdiag {V : Type} [Fintype V]
    (r : V → V → Prop) (Y : Matrix V V ℚ)
    (hY : ∀ z i, 0 ≤ Y z i) (hpad : ∀ z, Y z z = 0)
    (hdel : ∀ z j, (∑ k, Y z k * poolingMatrix (poolingDelete r z) k j) ≤ 0) :
    ∀ z j, j ≠ z → (Y * poolingMatrix r) z j ≤ 0 := by
  classical
  intro z j hj
  apply le_trans _ (hdel z j)
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : k = z
  · subst k
    simp [hpad]
  apply mul_le_mul_of_nonneg_left _ (hY z k)
  by_cases e : r k j
  · have ed : poolingDelete r z k j := ⟨hk, hj, e⟩
    simp [poolingMatrix, e, ed]
  have ed : ¬ poolingDelete r z k j := fun h => e h.2.2
  have mono : j ∈ secondNeighbors (poolingDelete r z) k → j ∈ secondNeighbors r k := by
    intro h
    obtain ⟨hne, _, u, ha, hb⟩ := (template_mem_secondNeighbors _ _ _).mp h
    exact (template_mem_secondNeighbors _ _ _).mpr ⟨hne, e, u, ha.2.2, hb.2.2⟩
  by_cases h : j ∈ secondNeighbors (poolingDelete r z) k
  · simp [poolingMatrix, e, ed, h, mono h]
  · by_cases g : j ∈ secondNeighbors r k <;> simp [poolingMatrix, e, ed, h, g]

theorem pool_fixed_deletions_iff {V : Type} [Fintype V]
    (r : V → V → Prop) (Y : Matrix V V ℚ)
    (hY : ∀ z i, 0 ≤ Y z i) (hrow : ∀ z, ∃ i, 0 < Y z i) (hpad : ∀ z, Y z z = 0)
    (hdel : ∀ z j, (∑ k, Y z k * poolingMatrix (poolingDelete r z) k j) ≤ 0) :
    (∃ x : V → ℚ, (∀ z, 0 ≤ x z) ∧ (∃ z, 0 < x z) ∧
        ∀ j, (∑ z, x z * (Y * poolingMatrix r) z j) ≤ 0) ↔
    (∃ v : V → ℚ, (∀ i, 0 ≤ v i) ∧ (∃ i, 0 < v i) ∧
        ∀ j, (∑ i, v i * poolingMatrix r i j) ≤ 0) := by
  classical
  constructor
  · rintro ⟨x, hx, ⟨z, hz⟩, hc⟩
    obtain ⟨i, hi⟩ := hrow z
    let X : Matrix Unit V ℚ := fun _ k => x k
    have hn (k j : V) : 0 ≤ x k * Y k j := mul_nonneg (hx k) (hY k j)
    refine ⟨(X * Y) (), fun j => Finset.sum_nonneg (fun k _ => hn k j), ⟨i, ?_⟩, ?_⟩
    · exact lt_of_lt_of_le (mul_pos hz hi)
        (Finset.single_le_sum (fun k _ => hn k i) (Finset.mem_univ z))
    · intro j
      change ((X * Y) * poolingMatrix r) () j ≤ 0
      rw [Matrix.mul_assoc]
      exact hc j
  · rintro ⟨v, _, hv, hc⟩
    exact pool_of_standalone_certificate _ Y hY (pool_deletion_offdiag r Y hY hpad hdel)
      v hv hc

private theorem pool_common_scale {V : Type} [Fintype V] (w : V → ℚ)
    (hw : ∀ i, 0 < w i) :
    ∃ (d : ℕ) (u : V → ℕ), 0 < d ∧ (∀ i, 0 < u i) ∧
      ∀ i, (u i : ℚ) = (d : ℚ) * w i := by
  classical
  have frac (q : ℚ) (hq : 0 < q) :
      ∃ (b a : ℕ), 0 < b ∧ (a : ℚ) = (b : ℚ) * q := by
    refine ⟨q.den, q.num.toNat, q.den_pos, ?_⟩
    have hd : 0 < (q.den : ℚ) := by exact_mod_cast q.den_pos
    have hrepr : (q.num : ℚ) / (q.den : ℚ) = q := by exact?
    have he : (q.num : ℚ) = (q.den : ℚ) * q := by
      simpa only [mul_comm q] using (div_eq_iff hd.ne').mp hrepr
    have hn : 0 ≤ (q.num : ℚ) := he ▸ (mul_pos hd hq).le
    have hn' : 0 ≤ q.num := by exact_mod_cast hn
    calc
      (q.num.toNat : ℚ) = ((q.num.toNat : ℤ) : ℚ) := by norm_cast
      _ = (q.num : ℚ) := by rw [Int.toNat_of_nonneg hn']
      _ = _ := he
  choose b a hb ha using fun i => frac (w i) (hw i)
  let d := ∏ i, b i
  have hd : 0 < d := Finset.prod_pos fun i _ => hb i
  have dvd (i : V) : b i ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose c hc using dvd
  have he (i : V) : ((a i * c i : ℕ) : ℚ) = (d : ℚ) * w i := by
    rw [Nat.cast_mul, ha i, hc i, Nat.cast_mul]
    ring
  refine ⟨d, fun i => a i * c i, hd, ?_, he⟩
  intro i
  have hd' : 0 < (d : ℚ) := by exact_mod_cast hd
  have hi : 0 < ((a i * c i : ℕ) : ℚ) := (he i) ▸ mul_pos hd' (hw i)
  exact_mod_cast hi

private theorem pool_weighted_gap {V : Type} [Fintype V]
    (r : V → V → Prop) (i : V) (w : V → ℚ) :
    (∑ j, poolingMatrix r i j * w j) =
      (∑ j ∈ firstNeighbors r i, w j) - ∑ j ∈ secondNeighbors r i, w j := by
  classical
  have hf (s : Finset V) :
      (∑ j ∈ s, w j) = ∑ j : V, if j ∈ s then w j else 0 := by
    have he : Finset.univ.filter (fun j => j ∈ s) = s := by ext j; simp
    rw [← Finset.sum_filter, he]
  rw [hf (firstNeighbors r i), hf (secondNeighbors r i), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : r i j
  · have hs : j ∉ secondNeighbors r i :=
      fun hs => ((template_mem_secondNeighbors _ _ _).mp hs).2.1 h
    simp [poolingMatrix, firstNeighbors, h, hs]
  · by_cases hs : j ∈ secondNeighbors r i <;> simp [poolingMatrix, firstNeighbors, h, hs]

theorem pool_inverse_uniform_gap {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (A : Matrix V V ℚ) (hA : ∀ i j, 0 ≤ A i j)
    (hL : A * poolingMatrix r = 1) (hR : poolingMatrix r * A = 1) :
    ∃ (d : ℕ) (u : V → ℕ), 0 < d ∧ (∀ i, 0 < u i) ∧
      ∀ i, (∑ j ∈ firstNeighbors r i, u j) = (∑ j ∈ secondNeighbors r i, u j) + d := by
  classical
  let w (i : V) := ∑ k, A i k
  have hw (i : V) : 0 < w i := by
    by_contra! h
    have hz (k : V) : A i k = 0 := le_antisymm
      ((Finset.single_le_sum (fun j _ => hA i j) (Finset.mem_univ k)).trans h) (hA i k)
    have he := congrArg (fun B : Matrix V V ℚ => B i i) hL
    simpa [Matrix.mul_apply, hz] using he
  have hMw (i : V) : (∑ j, poolingMatrix r i j * w j) = 1 := by
    calc
      _ = ∑ k, ∑ j, poolingMatrix r i j * A j k := by
        simp only [w, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ k, (1 : Matrix V V ℚ) i k := by
        change (∑ k, (poolingMatrix r * A) i k) = _
        rw [hR]
      _ = 1 := by simp [Matrix.one_apply]
  obtain ⟨d, u, hd, hu, he⟩ := pool_common_scale w hw
  refine ⟨d, u, hd, hu, fun i => ?_⟩
  have hs : (∑ j, poolingMatrix r i j * (u j : ℚ)) = (d : ℚ) := by
    simp_rw [he]
    calc
      _ = (d : ℚ) * ∑ j, poolingMatrix r i j * w j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [hMw, mul_one]
  rw [pool_weighted_gap] at hs
  have heq : (∑ j ∈ firstNeighbors r i, (u j : ℚ)) =
      (∑ j ∈ secondNeighbors r i, (u j : ℚ)) + (d : ℚ) := by linarith
  exact_mod_cast heq

theorem pool_inverse_forces_notP {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r) (A : Matrix V V ℚ)
    (hA : ∀ i j, 0 ≤ A i j) (hL : A * poolingMatrix r = 1)
    (hR : poolingMatrix r * A = 1) : ¬ P := by
  obtain ⟨d, u, hd, hu, hgap⟩ := pool_inverse_uniform_gap r A hA hL hR
  letI (i : V) : Nonempty (Fin (u i)) := ⟨⟨0, hu i⟩⟩
  let F (i : V) := Fin (u i)
  letI : Nonempty (Sigma F) := by
    obtain ⟨i⟩ := ‹Nonempty V›
    exact ⟨⟨i, ⟨0, hu i⟩⟩⟩
  intro hP
  obtain ⟨v, hv⟩ := hP (Sigma F) (templateBlowup F r) (templateBlowup_oriented F hr)
  obtain ⟨hf, hs⟩ := templateBlowup_cards F r hr v
  rw [hf, hs] at hv
  simp only [F, Fintype.card_fin] at hv
  have := hgap v.1
  omega
```
