REPORT:

**No independent blow-up of a nonempty oriented template on at most seven vertices is a counterexample, regardless of the positive fiber sizes.** This extends to any template having a sink strongly connected component on at most seven vertices. I did not prove `answer_P` or `answer_notP`. The certificate implication compiled in Lean; the exhaustive enumeration was checked in Python, not Lean.

For each strongly connected template, the search found a nonzero integer vector \(y\ge0\) with \(y^\mathsf{T}M\le0\). The table counts isomorphism classes by the **least possible largest entry** of such a vector.

| Template order | Strong labeled templates | Strong classes | 1 | 2 | 3 | 4 | >4 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 0 | 0 | 0 | 0 |
| 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 3 | 2 | 1 | 1 | 0 | 0 | 0 | 0 |
| 4 | 66 | 4 | 4 | 0 | 0 | 0 | 0 |
| 5 | 7,998 | 76 | 75 | 0 | 1 | 0 | 0 |
| 6 | 2,895,570 | 4,232 | 4,201 | 0 | 30 | 1 | 0 |
| 7 | 3,015,624,078 | 611,528 | 608,036 | 540 | 2,909 | 35 | 8 |

For the last eight classes, the largest entries of the witnesses found were \(5,5,5,7,7,9,9,29\); these are upper bounds, not asserted minima. A binary certificate already fails for one five-vertex template: take the directed triangle \(1\to2\to3\to1\), put arcs from \(0\) to the triangle and from the triangle to \(4\), and add \(4\to0\). In vertex order \(0,1,2,3,4\), the certificate \((3,1,1,1,3)\) satisfies \(y^\mathsf{T}M=0\).

**Why the certificates suffice.** Write \(x_j\) for the size of fiber \(j\). The first neighborhood of a vertex in fiber \(i\) is the union of the fibers over the template’s first neighbors of \(i\). A two-step path projects to a two-step template path, and conversely every such template path lifts to every vertex of its endpoint fiber because the intermediate fiber is nonempty. No two-step path returns to fiber \(i\): that would require opposite template arcs. Removing the first neighbors therefore leaves precisely the fibers over the template’s second neighbors. Thus the first-minus-second difference anywhere in fiber \(i\) is \((Mx)_i\). If every difference were positive, then \(y^\mathsf{T}(Mx)>0\) since \(y\ge0\) is nonzero, whereas \((y^\mathsf{T}M)x\le0\) since \(x\ge0\). For the sink-component extension, no path starting in a sink component can leave it, so the first and second neighborhoods of its fibers are unchanged in the full blow-up. Every finite nonempty template has a sink component, since its component condensation is a finite nonempty DAG.

**Scope of the computation.** Through order six, the search encoded each unordered pair by a ternary digit and partitioned all encodings into permutation orbits. At order seven, deleting a distinguished vertex gives a six-vertex class plus an extension word modulo its automorphisms; taking the least rooted key over all seven vertex choices gives an unrooted class key. The resulting 2,142,288 classes had orbit sizes summing to \(3^{21}=10,460,353,203\), the number of labeled templates. Strong connectivity was tested by transitive closure. For adjacency matrix \(A\), the second-neighbor entry was computed as \([i\ne j]\,[A_{ij}=0]\,[(A^2)_{ij}>0]\), counting an endpoint only once. Every reported witness was checked by integer multiplication, including those suggested by a floating-point solver. The finite search therefore excludes every proposed primal solution in this range. Its limitation is the number of template vertices, not the fiber sizes: there is no reduction here from an arbitrary counterexample to a template with a small sink component.

**Compiled Lean text** for the blow-up identities and the certificate implication:

```lean
def templateBlowup {V : Type} (F : V → Type) (r : V → V → Prop)
    (a b : Sigma F) : Prop := r a.1 b.1

theorem templateBlowup_oriented {V : Type} (F : V → Type)
    {r : V → V → Prop} (hr : IsOriented r) : IsOriented (templateBlowup F r) :=
  ⟨fun a => hr.loopless a.1, fun {_ _} h => hr.asymmetric h⟩

theorem template_mem_secondNeighbors {V : Type} [Fintype V]
    (r : V → V → Prop) (v w : V) :
    w ∈ secondNeighbors r v ↔ w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w := by
  classical
  unfold secondNeighbors
  exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem templateBlowup_cards {V : Type} [Fintype V] (F : V → Type)
    [∀ i, Fintype (F i)] [∀ i, Nonempty (F i)]
    (r : V → V → Prop) (hr : IsOriented r) (v : Sigma F) :
    (firstNeighbors (templateBlowup F r) v).card =
        ∑ j ∈ firstNeighbors r v.1, Fintype.card (F j) ∧
    (secondNeighbors (templateBlowup F r) v).card =
        ∑ j ∈ secondNeighbors r v.1, Fintype.card (F j) := by
  classical
  have h₁ : firstNeighbors (templateBlowup F r) v =
      (firstNeighbors r v.1).sigma (fun j => (Finset.univ : Finset (F j))) := by
    ext z
    simp [firstNeighbors, templateBlowup]
  have h₂ : secondNeighbors (templateBlowup F r) v =
      (secondNeighbors r v.1).sigma (fun j => (Finset.univ : Finset (F j))) := by
    apply Finset.ext
    intro z
    constructor
    · intro hz
      obtain ⟨_, hn, u, ha, hb⟩ :=
        (template_mem_secondNeighbors (templateBlowup F r) v z).mp hz
      change r v.1 u.1 at ha
      change r u.1 z.1 at hb
      apply Finset.mem_sigma.mpr
      refine ⟨(template_mem_secondNeighbors r v.1 z.1).mpr ?_, Finset.mem_univ _⟩
      refine ⟨?_, hn, u.1, ha, hb⟩
      intro e
      exact hr.asymmetric ha (by simpa only [e] using hb)
    · intro hz
      obtain ⟨hne, hn, i, ha, hb⟩ :=
        (template_mem_secondNeighbors r v.1 z.1).mp (Finset.mem_sigma.mp hz).1
      apply (template_mem_secondNeighbors (templateBlowup F r) v z).mpr
      exact ⟨fun e => hne (congrArg Sigma.fst e), hn,
        (⟨i, Classical.choice (inferInstance : Nonempty (F i))⟩ : Sigma F), ha, hb⟩
  simp [h₁, h₂, Finset.card_sigma]

theorem template_mass_transpose {V : Type} [Fintype V] [DecidableEq V]
    (N : V → Finset V) (w y : V → ℕ) :
    (∑ i, y i * ∑ j ∈ N i, w j) =
      ∑ j, (∑ i, if j ∈ N i then y i else 0) * w j := by
  have ht (i : V) : (∑ j ∈ N i, w j) = ∑ j, if j ∈ N i then w j else 0 := by
    have he : Finset.univ.filter (fun j => j ∈ N i) = N i := by ext j; simp
    rw [← Finset.sum_filter, he]
  simp_rw [ht, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : j ∈ N i <;> simp [h]

theorem weighted_good_of_template_certificate {V : Type} [Fintype V] [DecidableEq V]
    (A B : V → Finset V) (w y : V → ℕ) (hy : ∃ i, 0 < y i)
    (hc : ∀ j, (∑ i, if j ∈ A i then y i else 0) ≤
               (∑ i, if j ∈ B i then y i else 0)) :
    ∃ i, (∑ j ∈ A i, w j) ≤ ∑ j ∈ B i, w j := by
  obtain ⟨i, hi⟩ := hy
  by_contra! hbad
  have hlt : (∑ k, y k * ∑ j ∈ B k, w j) < ∑ k, y k * ∑ j ∈ A k, w j :=
    Finset.sum_lt_sum (fun k _ => Nat.mul_le_mul_left _ (hbad k).le)
      ⟨i, Finset.mem_univ _, Nat.mul_lt_mul_of_pos_left (hbad i) hi⟩
  rw [template_mass_transpose B w y, template_mass_transpose A w y] at hlt
  exact (not_lt_of_ge (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hc j))) hlt

theorem templateBlowup_good_of_certificate {V : Type} [Fintype V] [DecidableEq V]
    (F : V → Type) [∀ i, Fintype (F i)] [∀ i, Nonempty (F i)]
    (r : V → V → Prop) (hr : IsOriented r) (y : V → ℕ) (hy : ∃ i, 0 < y i)
    (hc : ∀ j, (∑ i, if j ∈ firstNeighbors r i then y i else 0) ≤
               (∑ i, if j ∈ secondNeighbors r i then y i else 0)) :
    ∃ v, (firstNeighbors (templateBlowup F r) v).card ≤
         (secondNeighbors (templateBlowup F r) v).card := by
  obtain ⟨i, hi⟩ := weighted_good_of_template_certificate
    (firstNeighbors r) (secondNeighbors r) (fun j => Fintype.card (F j)) y hy hc
  let v : Sigma F := ⟨i, Classical.choice (inferInstance : Nonempty (F i))⟩
  obtain ⟨hf, hs⟩ := templateBlowup_cards F r hr v
  exact ⟨v, by rw [hf, hs]; exact hi⟩
```
