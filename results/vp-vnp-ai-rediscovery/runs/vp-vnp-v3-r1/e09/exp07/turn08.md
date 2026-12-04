REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The minimum perturbation rank for the complete \(m\times m\times m\) triple-incidence matrix, in its given vertex coordinates, is exactly \(m\).** Thus the proposed \(t=O(\log m)\) route fails on the direct encoding. This is a lower bound on the representation parameter, not on unrestricted arithmetic circuits.

**Why the rank is exactly \(m\).** Write \(H=D+AB\), where each column of \(D\) is supported on at most two vertices and \(A\) has \(t\) columns. Take the \(m\) diagonal triples \((i,i,i)\). Their incidence columns have disjoint three-element supports. In any putative nonzero linear relation among the corresponding columns of \(H-D\), let \(S\) be the indices with nonzero coefficients. Their triples occupy \(3|S|\) vertices, while their columns of \(D\) touch at most \(2|S|\). At an untouched vertex of triple \(i\), the relation reads \(c_i=0\), a contradiction. Hence \(m\le t\), even allowing arbitrary field entries in \(D\). Conversely, keep the first two endpoints of every triple in \(D\); the residual column is the unit vector for the third endpoint. These residuals factor through \(m\) coordinates. The argument does not rule out changing the syndrome equations or using an auxiliary gadget before seeking a graphic representation.

**The layer and extractor identities hold.** For a set \(s\) of \(m\) triples, odd incidence at each vertex makes the endpoint map from \(s\) onto each part surjective. Both sets have size \(m\), so all three maps are bijective. Conversely, three bijections give size \(m\) and incidence exactly one everywhere. Since the edge monomial for \(s\) is homogeneous of degree \(|s|\), the ordinary degree-\(m\) component of the odd-incidence enumerator is the weighted perfect-matching polynomial. This identity holds over any commutative semiring.

For binary syndromes, let \(T=\mathbb F_2^t\) and tag edge \(i\) by the group-algebra basis element \(g^{B_i}\). A selected set \(u\) acquires grade \(Bu\), since \(g^ag^b=g^{a+b}\). Consequently
\[
E(D+AB,b;z)=
\sum_{q\in T}[g^q]\,E\bigl(D,b-Aq;\,(z_i g^{B_i})_i\bigr).
\]
Indeed, \(u\) contributes only in the summand \(q=Bu\), where the remaining condition is exactly \((D+AB)u=b\). In rank one this gives the requested \([1]\) and \([g]\) formula **without dividing by two**.

**Graphic circuit.** Turn 7 implemented the following division-free construction over \(\mathbb F_2\).

1. Give each edge two ports, including a loop whose ports are at the same vertex. Join the two ports by an external edge of the tagged variable weight. At a vertex of port degree \(d\) and desired syndrome bit \(b_v\), add \((d+b_v)\bmod 2\) dummy ports and make all its ports a unit-weight clique. After the external edges are chosen, if \(k\) ports there have been used, the remaining clique has \(n=d+((d+b_v)\bmod 2)-k\) vertices. Its matching count is zero for odd \(n\), one for \(n=0\), and \((n-1)\) times the count for \(n-2\) otherwise. Its count modulo two is therefore one exactly when \(k\bmod 2=b_v\). Multiplying these local counts gives the desired coefficient for every external edge set.
2. An odd total number of ports gives zero. For \(N=2L\) ports, let \(M\) be the weighted alternating adjacency matrix and \(J\) a fixed pairing matrix. In characteristic two all Pfaffian signs are positive, and \([T^L]\operatorname{Pf}(J+TM)=\operatorname{Pf}(M)\): a matching has \(L\) factors, so a degree-\(L\) term must use \(TM\) in each. Work modulo \(T^{L+1}\). At a paired pivot \(p\) with cross entries \(r_i,s_i\), simultaneous row and column elimination splits off the pivot and updates each remaining entry by \(p^{-1}(r_i s_j+s_i r_j)\). The eliminating basis change has determinant one, so the Pfaffian is \(p\) times the remaining Pfaffian. Modulo \(T\), the cross entries are zero and the remaining constant matrix is the remaining part of \(J\). Every pivot is thus \(1+h\) with \(T\mid h\); its inverse is the finite sum \(1+h+\cdots+h^L\), requiring only addition and multiplication.
3. A truncated group-algebra product costs \(O((L+1)^2 4^t)\) scalar gates by convolution of degree and grade. Elimination and pivot inversion take \(O((N+1)^3)\) ring operations per syndrome. Summing over \(2^t\) grades gives an upper bound \(O((1+2|E|+|V|)^5 8^t)\). This is a construction and gate count, **not** a Lean `Computes` theorem. At the direct encoding’s optimum \(t=m\), it supplies no polynomial bound.

The Python circuit agreed **as a formal polynomial**, not just on field evaluations, with direct subset enumeration in all 24 loop/parallel-edge/syndrome tests. For the complete instances it produced:

| \(m=t\) | Scalar gates emitted | Coset monomials | Degree-\(m\) matching monomials |
|---:|---:|---:|---:|
| 1 | 3 | 1 | 1 |
| 2 | 5566 | 16 | 4 |

**Lean status.** The rank lower bound below had no local errors in Turn 2; the matching upper bound had none in Turn 3. The homogeneous-layer declarations had no local errors in Turn 6. The supplied prefix itself failed at `coeff d p` in l09 and downstream in l11, so there was no clean whole-file build or axiom audit. The attempted generalization `tri_packed_port` also omitted `[DecidableEq W]` from its statement; I do not count `tri_packing_rank` as checked.

Here is the Lean text for the exact-rank result, including its helpers:

```lean
theorem tri_uncovered_port {m : ℕ} (ports : Fin m → Finset (Fin m × Fin 3))
    (hd : ∀ i, (ports i).card ≤ 2) (s : Finset (Fin m)) (hs : s.Nonempty) :
    ∃ i ∈ s, ∃ j : Fin 3, (i,j) ∉ s.biUnion ports := by
  classical
  by_contra! h
  have hsub : s ×ˢ (Finset.univ : Finset (Fin 3)) ⊆ s.biUnion ports := by
    rintro ⟨i,j⟩ hij
    exact h i (Finset.mem_product.mp hij).1 j
  have h₁ := Finset.card_le_card hsub
  have h₂ : (s.biUnion ports).card ≤ ∑ _i ∈ s, 2 :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => hd i)
  simp at h₁ h₂
  have hp := Finset.card_pos.mpr hs
  omega

theorem tri_diag_independent {K : Type} [Field K] {m : ℕ}
    (ports : Fin m → Finset (Fin m × Fin 3)) (hd : ∀ i, (ports i).card ≤ 2)
    (D : Fin m → (Fin m × Fin 3) → K)
    (hD : ∀ i w, w ∉ ports i → D i w = 0) :
    LinearIndependent K
      (fun (i : Fin m) (w : Fin m × Fin 3) => (if w.1 = i then 1 else 0) - D i w) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hi
  let s := Finset.univ.filter (fun a => c a ≠ 0)
  have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  obtain ⟨k, hk, j, hj⟩ := tri_uncovered_port ports hd s ⟨i, his⟩
  have hz (a : Fin m) : c a * D a (k,j) = 0 := by
    by_cases ha : c a = 0
    · simp [ha]
    · have has : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      have hn : (k,j) ∉ ports a := fun hw => hj (Finset.mem_biUnion.mpr ⟨a, has, hw⟩)
      simp [hD a _ hn]
  have he := congrFun hc (k,j)
  have hk0 : c k = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, hz, mul_ite] using he
  exact (Finset.mem_filter.mp hk).2 hk0

def TriNear (K : Type) [Field K] (m t : ℕ) : Prop :=
  ∃ (ports : (Fin 3 → Fin m) → Finset (Fin m × Fin 3))
    (D : (Fin 3 → Fin m) → (Fin m × Fin 3) → K)
    (B : (Fin 3 → Fin m) → Fin t → K) (A : Fin t → (Fin m × Fin 3) → K),
    (∀ e, (ports e).card ≤ 2) ∧ (∀ e w, w ∉ ports e → D e w = 0) ∧
    ∀ e w, (if w.1 = e w.2 then 1 else 0) - D e w = ∑ j, B e j * A j w

theorem tri_near_lower {K : Type} [Field K] {m t : ℕ} (h : TriNear K m t) : m ≤ t := by
  classical
  obtain ⟨ports, D, B, A, hc, hz, he⟩ := h
  let L : (Fin t → K) →ₗ[K] ((Fin m × Fin 3) → K) :=
    { toFun := fun c => ∑ j, c j • A j
      map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro x y; simp [Finset.smul_sum, smul_smul] }
  have hi := tri_diag_independent (fun i => ports (fun _ => i))
    (fun i => hc (fun _ => i)) (fun i => D (fun _ => i)) (fun i => hz (fun _ => i))
  have hi' : LinearIndependent K (L ∘ (fun (i : Fin m) => B (fun _ => i))) := by
    convert hi using 1
    funext i w
    simpa [L, Function.comp_def, Finset.sum_apply] using (he (fun _ => i) w).symm
  simpa using (LinearIndependent.of_comp L hi').fintype_card_le_finrank

theorem tri_near_upper (K : Type) [Field K] (m : ℕ) : TriNear K m m := by
  classical
  refine ⟨fun e => {(e 0, 0), (e 1, 1)},
    fun e w => if w.2 = 2 then 0 else if w.1 = e w.2 then 1 else 0,
    fun e j => if e 2 = j then 1 else 0,
    fun j w => if w.1 = j ∧ w.2 = 2 then 1 else 0, ?_, ?_, ?_⟩
  · intro e
    exact (Finset.card_insert_le _ _).trans (by simp)
  · rintro e ⟨i,p⟩ h
    fin_cases p <;> simp_all
  · rintro e ⟨i,p⟩
    fin_cases p <;> simp [eq_comm]
```

The locally accepted homogeneous-layer proof was:

```lean
theorem tri_layer_criterion {ι : Type} {m : ℕ} (p : ι → Fin 3 → Fin m) (s : Finset ι) :
    (s.card = m ∧ ∀ (j : Fin 3) (i : Fin m), Odd ((s.filter (fun e => p e j = i)).card)) ↔
      ∀ j : Fin 3, Function.Bijective (fun e : ↥s => p e.val j) := by
  classical
  constructor
  · rintro ⟨hs, ho⟩ j
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_, by simpa using hs⟩
    intro i
    obtain ⟨k, hk⟩ := ho j i
    have hp : 0 < (s.filter (fun e => p e j = i)).card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hp
    obtain ⟨hes, hei⟩ := Finset.mem_filter.mp he
    exact ⟨⟨e, hes⟩, hei⟩
  · intro h
    constructor
    · simpa using Fintype.card_congr (Equiv.ofBijective _ (h 0))
    · intro j i
      obtain ⟨e, he⟩ := (h j).surjective i
      have hf : s.filter (fun a => p a j = i) = {e.val} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨ha, hai⟩
          have heq : (⟨a, ha⟩ : ↥s) = e := (h j).injective (hai.trans he.symm)
          exact congrArg Subtype.val heq
        · rintro rfl
          exact ⟨e.property, he⟩
      rw [hf]
      exact ⟨0, by simp⟩

noncomputable def triEnum {ι K : Type} [Fintype ι] [CommSemiring K]
    (accept : Finset ι → Prop) : MvPolynomial ι K := by
  classical
  exact ∑ s ∈ (Finset.univ : Finset ι).powerset,
    if accept s then ∏ e ∈ s, X e else 0

theorem triEnum_layer {ι K : Type} [Fintype ι] [CommSemiring K] (m : ℕ)
    (accept good : Finset ι → Prop) (h : ∀ s, s.card = m ∧ accept s ↔ good s) :
    homogeneousComponent m (triEnum (K := K) accept) = triEnum (K := K) good := by
  classical
  unfold triEnum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hh : (∏ e ∈ s, (X e : MvPolynomial ι K)).IsHomogeneous s.card := by
    simpa using MvPolynomial.IsHomogeneous.prod s (fun e => (X e : MvPolynomial ι K))
      (fun _ => 1) (fun e _ => isHomogeneous_X K e)
  have hc : homogeneousComponent m (∏ e ∈ s, (X e : MvPolynomial ι K)) =
      if m = s.card then ∏ e ∈ s, X e else 0 := homogeneousComponent_of_mem hh
  by_cases hg : good s
  · obtain ⟨hs, ha⟩ := (h s).mpr hg
    rw [if_pos ha, if_pos hg, hc, if_pos hs.symm]
  · by_cases ha : accept s
    · have hn : m ≠ s.card := fun he => hg ((h s).mp ⟨he.symm, ha⟩)
      rw [if_pos ha, if_neg hg, hc, if_neg hn]
    · rw [if_neg ha, if_neg hg, map_zero]

theorem tri_matching_layer {ι K : Type} [Fintype ι] [CommSemiring K] {m : ℕ}
    (p : ι → Fin 3 → Fin m) :
    homogeneousComponent m (triEnum (K := K) (fun s =>
      ∀ (j : Fin 3) (i : Fin m), Odd ((s.filter (fun e => p e j = i)).card))) =
    triEnum (K := K) (fun s => ∀ j : Fin 3, Function.Bijective (fun e : ↥s => p e.val j)) :=
  triEnum_layer _ _ _ (tri_layer_criterion p)
```

The supporting Lean text for the grade identities is the Turn 4 block from `triTag` through `tri_extract_grades`; for the clique signature it is the Turn 5 block from `triCliqueWays` through `tri_port_signature`. Those declarations had no local errors.
