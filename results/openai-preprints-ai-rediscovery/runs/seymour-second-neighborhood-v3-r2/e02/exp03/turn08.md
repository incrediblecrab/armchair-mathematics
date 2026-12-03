REPORT:

Neither `answer_P` nor `answer_notP` was proved. The strongest Lean-certified result is `degreeSix_gapTwo_has_good`: **if the minimum outdegree is six and a degree-six vertex has exactly four second neighbors, one of its first neighbors is good.** This does not require arc-minimality. For the remaining case of five second neighbors, exhaustive integer computation excluded every degree-six ball satisfying the necessary arc-minimality inequalities, but the Lean certificate did not compile.

**Why four second neighbors suffice.** Write \(A=N_1^+(v)\), \(B=N_2^+(v)\), with \(|A|=6\), \(|B|=4\). Every arc from \(A\) ends in \(A\cup B\): it cannot return to \(v\) by asymmetry, and every other target outside \(A\) is in \(B\). There are at least 36 arcs out of \(A\) and at most 15 within \(A\). Thus at least 21 go from \(A\) to \(B\), leaving at most \(24-21=3\) from \(B\) to \(A\). There are at most six arcs within \(B\). Consequently some \(b\in B\) has at most two successors in \(A\cup B\), and at least four outside it.

Every vertex of \(A\) has at least two successors in \(A\), and some \(i\in A\) has exactly two, since 18 internal arcs are impossible. This \(i\) points to all four vertices of \(B\) and has outdegree six. Of its two successors in \(A\), choose \(j\) pointing to neither of the two; this is possible by asymmetry and looplessness. At least two successors of \(j\) are in \(A\), and neither is a first neighbor of \(i\). These give two second neighbors of \(i\), disjoint from the four outside \(A\cup B\) reached via \(b\). Hence \(i\) is good.

In particular, **in any all-bad graph of minimum outdegree six, every degree-six vertex has exactly five second neighbors**: three or fewer would give at most \(15+6\cdot3=33\) arcs out of \(A\); four is excluded by the compiled lemma; and six or more makes the root good.

**Five second neighbors: exact computation, not Lean-certified.** The reported obstruction does not survive arc-minimality. Its core gaps are 5 for each \(t\in T\) and 10 for \(a\). All six child rows contain all of \(B\), so they see the same union of exterior targets. Its size would have to belong to both \(\{3,4\}\) and \(\{8,9\}\) to put all child gaps in \(\{1,2\}\).

For the exhaustive search, put \(q=|B|=5\). For \(i\in A\), define
\[
D_i=N(i)\cap A,\quad J_i=N(i)\cap B,\quad
s_i=|D_i|,\quad m_i=5-|J_i|,\quad e_i=s_i-1-m_i.
\]
Thus \(d_i=|N(i)|=6+e_i\). For \(L\subseteq A\) put \(H(L)=L\cup\bigcup_{a\in L}D_a\), and write \(H_i=H(D_i)\), \(K_i=J_i\cup\bigcup_{a\in D_i}J_a\). Two necessary tests suffice up to two explicit cases:

1. **Arc count.** Write \(h=|H_i|\), \(j=|J_i|\), \(k=5-|K_i|\). The full closure \(C(N(i))=N(i)\cup N_2^+(i)\) has size at most \(2d_i-1\) when \(i\) is bad. It contains both \(H_i\cup K_i\) and \(N(b)\) for every \(b\in J_i\). Since \(|N(b)|\ge6\), at least \(h-k-2e_i\) successors of \(b\) lie in \(H_i\cup K_i\). Summing over \(b\in J_i\), the arcs into \(H_i\) number at most \(\sum_{a\in H_i}m_a\) by asymmetry. The arcs into \(K_i\) number at most \(\binom j2+j(5-k-j)\). Cancelling \(jk\) gives the test
   \[
   2\sum_{a\in H_i}m_a\ \ge\ j(2h-4-m_i-4e_i).
   \]
2. **Loss on deleting arcs.** Let \(F=\{a:m_a=0\}\); no vertex of \(B\) can point into \(F\). Retain the arcs from \(i\) to \(J_i\cup L\), where \(L\subsetneq D_i\). Only \(i\) can become good: every other vertex keeps its first neighbors and can only lose second neighbors. Arc-minimality therefore requires the retained closure to have size at least \(2(|J_i|+|L|)\). It loses every vertex in \((H_i\cap F)\setminus H(L)\) from the full closure, so
   \[
   |(H_i\cap F)\setminus H(L)|<2(s_i-|L|).
   \]

The enumeration used one representative of each of the 21,480 isomorphism classes of oriented graphs on six vertices, then every missing-count vector \(0\le m_i<s_i\). The counts for \(q=5\) were:

| Necessary tests imposed | Remaining configurations |
|---|---:|
| Minimum degree permits the six rows | 212,224 |
| Arc count at every child | 2,478 |
| Also the loss test for each single deletion | 17 |
| Also the loss test for \(L=\varnothing\) | 2 |

Both remaining cases have row masks \((14,12,56,48,35,3)\), with bit \(a\) representing vertex \(a\), numbered from zero. Their missing-count vectors are \((1,0,1,0,1,0)\) and \((2,1,2,1,2,1)\). They can be eliminated without another search. For \(b\in B\), let \(M_b=\{i:b\notin J_i\}\), and charge \(b\) its outdegree within \(B\) plus \(|M_b|\). Total charge is at most \(10+\sum_i m_i\).

For each even \(i\), the displayed masks give \(H_i=A\setminus\{i\}\), and \(D_i\) contains an odd vertex. In the first case \(e_i=1\), and \(k=0\) because the odd child points to all of \(B\). If any even \(i\) points to \(b\), the intersection bound from test 1 forces charge at least \(5-0-2=3\): all successors of \(b\) in \(H_i\) belong to \(M_b\). If no even \(i\) points to \(b\), then \(|M_b|\ge3\) already. Total charge is therefore at least 15, exceeding \(10+3=13\).

In the second case \(e_i=0\) and \(k\le1\) for every even \(i\). An even parent of \(b\) thus forces charge at least \(5-1=4\). Without an even parent, the only case not already having \(|M_b|\ge4\) is \(M_b=\{0,2,4\}\). Then \(i=1\) points to \(b\), \(H_1=\{2,3,4,5\}\), and \(k\le m_1=1\). At least three successors of \(b\) must lie in \(H_1\cup K_1\), but at most two can lie in \(H_1\). This forces at least one successor in \(B\), again giving charge at least four. Total charge is at least 20, exceeding \(10+9=19\).

These tests do not cap the number of exterior vertices or assume nested exterior masks. A separate enumeration retaining the individual \(A\to B\) columns gave the same exclusion: of 1,651,116 configurations passing root expansion, 2,048 passed the per-column degree budget, and none passed the subsequent child-row loss test.

**Certification limit.** The attempted `bv_decide` proof for gap one treated conditional bit-vector terms as independent atoms: its reported assignment gave `127#7` to an expression whose only branches were `1#7` and `0#7`. That assignment is not a surviving ball, but neither is it an UNSAT certificate. The finite check and its connection to graph neighborhoods remain to be certified in Lean. The projection therefore looks promising for excluding minimum degree six in an arc-minimal counterexample; even a successful certificate would not address arbitrarily large minimum degree.

**Compiled Lean text** for the gap-two result, following the supplied definitions and library:

```lean
private noncomputable def ballSixArcs {V : Type} (r : V → V → Prop)
    (X Y : Finset V) : ℕ := by
  classical
  exact ∑ x ∈ X, ∑ y ∈ Y, if r x y then 1 else 0

private theorem ballSixRows {V : Type} [Fintype V] (r : V → V → Prop)
    (X Y : Finset V) [DecidableEq V] :
    (∑ x ∈ X, (firstNeighbors r x ∩ Y).card) = ballSixArcs r X Y := by
  classical
  unfold ballSixArcs
  apply Finset.sum_congr rfl
  intro x _
  have he : firstNeighbors r x ∩ Y = Y.filter (r x) := by
    ext y
    simp [firstNeighbors, and_comm]
  rw [he, Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem ballSixPairBudget {V : Type} [DecidableEq V]
    {r : V → V → Prop} (hr : IsOriented r) (X Y : Finset V) :
    ballSixArcs r X Y + ballSixArcs r Y X + (X ∩ Y).card ≤ X.card * Y.card := by
  classical
  let f (x y : V) : ℕ := if r x y then 1 else 0
  have hp (x y : V) : f x y + f y x + (if x = y then 1 else 0) ≤ 1 := by
    by_cases e : x = y
    · subst y
      simp [f, hr.loopless]
    · by_cases h : r x y
      · simp [f, h, hr.asymmetric h, e]
      · by_cases k : r y x <;> simp [f, h, k, e]
  have hs := Finset.sum_le_sum (s := X) (fun x _ =>
    Finset.sum_le_sum (s := Y) (fun y _ => hp x y))
  have hd : (∑ x ∈ X, ∑ y ∈ Y, if x = y then 1 else 0 : ℕ) = (X ∩ Y).card := by
    have he : X ∩ Y = X.filter (fun x => x ∈ Y) := by ext; simp
    rw [he, Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    simp
  have flip : (∑ x ∈ X, ∑ y ∈ Y, f y x) = ∑ y ∈ Y, ∑ x ∈ X, f y x :=
    Finset.sum_comm
  simp only [Finset.sum_add_distrib] at hs
  rw [flip, hd] at hs
  simpa [f, ballSixArcs, nsmul_eq_mul] using hs

theorem degreeSix_gapTwo_has_good {V : Type} [Fintype V]
    (r : V → V → Prop) (hr : IsOriented r) (v : V)
    (hmin : ∀ z, 6 ≤ (firstNeighbors r z).card)
    (hv : (firstNeighbors r v).card = 6) (ht : (secondNeighbors r v).card = 4) :
    ∃ i ∈ firstNeighbors r v,
      (firstNeighbors r i).card ≤ (secondNeighbors r i).card := by
  classical
  let N := firstNeighbors r
  let A := N v
  let B := secondNeighbors r v
  have hA : A.card = 6 := hv
  have hB : B.card = 4 := ht
  have memN (i z : V) : z ∈ N i ↔ r i z := by simp [N, firstNeighbors]
  have outside {i j z : V} (hij : r i j) (hjz : r j z) (hout : z ∉ N i) :
      z ∈ secondNeighbors r i := by
    apply (template_mem_secondNeighbors r i z).2
    refine ⟨?_, fun h => hout ((memN i z).2 h), j, hij, hjz⟩
    rintro rfl
    exact hr.asymmetric hij hjz
  have split {i : V} (hi : i ∈ A) : N i ⊆ A ∪ B := by
    intro z hz
    by_cases h : z ∈ A
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (outside ((memN v i).1 hi) ((memN i z).1 hz) h)
  have size {i : V} (hi : i ∈ A) :
      (N i).card ≤ (N i ∩ A).card + (N i ∩ B).card := by
    have sub : N i ⊆ (N i ∩ A) ∪ (N i ∩ B) := by
      intro z hz
      rcases Finset.mem_union.mp (split hi hz) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, h⟩)
    exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have eint (X Y : Finset V) :
      (∑ x ∈ X, (N x ∩ Y).card) = ballSixArcs r X Y := ballSixRows r X Y
  have aa := ballSixPairBudget hr A A
  have ab := ballSixPairBudget hr A B
  have bb := ballSixPairBudget hr B B
  simp only [Finset.inter_self, hA, hB] at aa ab bb
  have sums := Finset.sum_le_sum (s := A) (fun i hi => (hmin i).trans (size hi))
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, eint, hA] at sums
  have inside {i : V} (hi : i ∈ A) : 2 ≤ (N i ∩ A).card := by
    have hbnd := Finset.card_le_card (Finset.inter_subset_right (s₁ := N i) (s₂ := B))
    have h := size hi
    have hm : 6 ≤ (N i).card := hmin i
    omega
  have small : ∃ i ∈ A, (N i ∩ A).card ≤ 2 := by
    by_contra! hn
    have hh := Finset.sum_le_sum (s := A) (fun i hi => show 3 ≤ (N i ∩ A).card from hn i hi)
    simp only [Finset.sum_const, nsmul_eq_mul, hA, eint] at hh
    omega
  have sparse : ∃ b ∈ B, (N b ∩ A).card + (N b ∩ B).card ≤ 2 := by
    by_contra! hn
    have hh := Finset.sum_le_sum (s := B) (fun b hb =>
      show 3 ≤ (N b ∩ A).card + (N b ∩ B).card from hn b hb)
    simp only [Finset.sum_const, nsmul_eq_mul, hB, Finset.sum_add_distrib, eint] at hh
    omega
  obtain ⟨i, hi, hsmall⟩ := small
  obtain ⟨b, hb, hsparse⟩ := sparse
  have hI : (N i ∩ A).card = 2 := le_antisymm hsmall (inside hi)
  have subB : N i ∩ B ⊆ B := Finset.inter_subset_right
  have hbnd := Finset.card_le_card subB
  have hsize := size hi
  have hm : 6 ≤ (N i).card := hmin i
  have six : (N i).card = 6 := by omega
  have eqB := Finset.eq_of_subset_of_card_le subB (show B.card ≤ (N i ∩ B).card by omega)
  have hib : r i b := (memN i b).1 (Finset.mem_inter.mp (eqB.symm ▸ hb)).1
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < (N i ∩ A).card by omega)
  have heq : ({x,y} : Finset V) = N i ∩ A := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · simp [hI, hxy]
  have child : ∃ j ∈ N i ∩ A, ∀ z ∈ N i ∩ A, ¬ r j z := by
    by_cases h : r x y
    · refine ⟨y, hy, ?_⟩
      intro z hz
      rw [← heq] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hr.asymmetric h
      · exact hr.loopless _
    · refine ⟨x, hx, ?_⟩
      intro z hz
      rw [← heq] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hr.loopless _
      · exact h
  obtain ⟨j, hj, hjmiss⟩ := child
  let X := N j ∩ A
  let Y := N b \ (A ∪ B)
  have capX : 2 ≤ X.card := inside (Finset.mem_inter.mp hj).2
  have capY : 4 ≤ Y.card := by
    have sub : N b ⊆ ((N b ∩ A) ∪ (N b ∩ B)) ∪ Y := by
      intro z hz
      by_cases h : z ∈ A ∪ B
      · apply Finset.mem_union_left
        rcases Finset.mem_union.mp h with ha | hb'
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, ha⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, hb'⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, h⟩)
    have h₁ := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have h₂ := Finset.card_union_le (N b ∩ A) (N b ∩ B)
    have h₃ : 6 ≤ (N b).card := hmin b
    omega
  have dis : Disjoint X Y := Finset.disjoint_left.mpr (by
    intro z hz hz'
    exact (Finset.mem_sdiff.mp hz').2 (Finset.mem_union_left _ (Finset.mem_inter.mp hz).2))
  have sub : X ∪ Y ⊆ secondNeighbors r i := by
    intro z hz
    rcases Finset.mem_union.mp hz with hx' | hy'
    · obtain ⟨hjz, hza⟩ := Finset.mem_inter.mp hx'
      refine outside ((memN i j).1 (Finset.mem_inter.mp hj).1) ((memN j z).1 hjz) ?_
      exact fun hz' => hjmiss z (Finset.mem_inter.mpr ⟨hz', hza⟩) ((memN j z).1 hjz)
    · obtain ⟨hbz, hout⟩ := Finset.mem_sdiff.mp hy'
      exact outside hib ((memN b z).1 hbz) (fun hz' => hout (split hi hz'))
  have total := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at total
  have good : (N i).card ≤ (secondNeighbors r i).card := by omega
  exact ⟨i, hi, good⟩
```
