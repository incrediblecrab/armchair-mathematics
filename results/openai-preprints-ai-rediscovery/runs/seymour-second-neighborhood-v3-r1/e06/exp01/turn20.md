REPORT:

Neither `answer_P` nor `answer_notP` was proved. The main Lean-verified result settles the proposed gluing test in the negative: **for any two distinct vertices of an oriented graph, adding duals of the common double deletion cannot produce a global dual unless the two single-deletion cones already produce one.** Mutual forcing does not guarantee that they do. There is a four-vertex counterexample to that implication, not to \(P\).

**Why the common dual cannot rescue a pair.** Write \(R_G(y)=y^\top M_G\). A deletion dual is a nonnegative vector, extended by zero at the deleted vertices, whose residual in the induced graph is componentwise nonpositive. Suppose \(a,b,c\) are duals of \(G-d,G-v,G-\{d,v\}\), respectively, with \(a+b+c\ne0\) and \(R_G(a+b+c)\le0\). By asymmetry, exchange \(d,v\) if necessary so that \(v\not\to d\).

1. If \(R_G(a)_d<0\), then \(a\) is already a nonzero global dual. At every other column, restoring \(d\) leaves first neighbors unchanged and can only add exact second neighbors on the surviving vertices, so \(R_G(a)_j\le0\).
2. Otherwise \(R_G(b+c)_d\le-R_G(a)_d\le0\). Deleting \(v\) cannot change column \(d\) on the support of \(b+c\): a two-step path lost through \(v\) would require \(v\to d\). Thus \(R_{G-v}(b+c)_d\le0\).
3. At columns other than \(d\), restoring \(d\) to the double deletion preserves the dual inequalities for \(c\); \(b\) already satisfies them in \(G-v\). Hence \(b+c\) is a \(G-v\) dual. The two single-deletion vectors \(a,b+c\) have exactly the original nonzero sum. The converse takes \(c=0\).

This works for the entire cones, not just for preselected rays. The exact compiled Lean theorem is below; its definitions and helper proofs are in turn 6.

```lean
theorem common_iff_pair (r : V → V → Prop) (hr : IsOriented r)
    {d v : V} (hdv : d ≠ v) :
    (∃ a b c : V → ℤ, Away r d a ∧ Away r v b ∧
      Away (dropRel r v) d c ∧ c v = 0 ∧
      (∃ i, 0 < a i + b i + c i) ∧
      ∀ j, col r a j + col r b j + col r c j ≤ 0) ↔
    pairCloses r d v := by
  classical
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hcv, ⟨i, hi⟩, hg⟩
    by_cases h : r v d
    · have he : dropRel (dropRel r d) v = dropRel (dropRel r v) d := by
        funext j k
        apply propext
        simp only [dropRel]
        tauto
      have hc' : Away (dropRel r d) v c :=
        ⟨hcv, hc.nonneg, fun j => by rw [he]; exact hc.dual j⟩
      apply pairCloses_symm
      exact absorb_common_dual r hdv.symm (hr.asymmetric h) b a c hb ha hc' hc.vanish
        ⟨i, by linarith⟩ (fun j => by linarith [hg j])
    · exact absorb_common_dual r hdv h a b c ha hb hc hcv ⟨i, hi⟩ hg
  · rintro ⟨a, b, ha, hb, hpos, hg⟩
    refine ⟨a, b, fun _ => 0, ha, hb,
      ⟨rfl, fun _ => le_rfl, fun _ => by simp [col]⟩, rfl, ?_, ?_⟩
    · simpa only [add_zero] using hpos
    · simpa [col] using hg
```

**Exact certificates on both sides.** For the four-vertex graph with out-neighbor lists \((\{1,2\},\{2,3\},\{3\},\{0\})\), take \((d,v)=(2,3)\). The complete deletion cones and their full-graph residuals at the two heads are:

| Deleted vertices | Generator, in vertex order \(0,1,2,3\) | \((R_G(y)_2,R_G(y)_3)\) |
|---|---|---|
| \(2\) | \((1,1,0,1)\) | \((1,0)\) |
| \(3\) | \((0,0,1,0)\) | \((0,1)\) |
| \(2,3\) | \((0,1,0,0)\) | \((1,1)\) |

Each single deletion forces the opposite head. Nevertheless the price \((1,1)\) is strictly positive on every nonzero combination of all three cones. The graph itself has the global dual \((1,0,1,1)\) with residual identically zero. `FourVertexForcing.mutual_but_separated`, `strict_separators`, and `attained` compiled in turn 9.

The opposite behavior occurs on 14 vertices. Take two copies of the directed 7-cycle, each with chord \(0\to3\) in local coordinates. From vertices \(1,3,5,6\) in each copy add arcs to vertex \(4\) of the other copy. Number the copies \(0,\ldots,6\) and \(7,\ldots,13\), and take \(d=11,v=4\). For every \(G-d\) dual \(y\), Lean verified
\[
\sum_i y_i\le8y_v,\qquad \sum_i y_i\le9R_G(y)_d.
\]
The reverse inequalities with the heads exchanged hold by the copy symmetry. Thus both heads are forced and **no nonzero dual from either deletion alone is global**. Yet the indicators of the first and second copies are valid duals of the respective deletions, with full residuals
\[
e_{11}-e_4-4e_{12},\qquad e_4-e_{11}-4e_5.
\]
Their sum is a global dual. The graph, integral separating weights, universal inequalities, and two rays compiled in `TwoDeletionExample` in turn 12.

**Extent of the search.** Exact extreme-ray enumeration and integral separators gave the following counts. Pairs are counted once per unordered vertex pair in each strong isomorphism-class representative, not modulo its automorphisms.

| Order | Strong classes | Ordered forced pairs | Mutual pairs | One deletion ray suffices | Pair strictly separated |
|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 3 | 0 | 0 | 0 |
| 4 | 4 | 25 | 4 | 3 | 1 |
| 5 | 76 | 666 | 104 | 77 | 27 |
| 6 | 4,232 | 42,372 | 5,490 | 4,594 | 896 |

A common dual can still change **which prices** separate, despite never changing **whether gluing is possible**. For example, on the strongly connected 133-vertex cycle-and-path instance of turn 7, prices \(tR_d+R_v\) strictly separate the single-deletion cones exactly for \(t>103/78\); including the double-deletion cone requires \(t>24\). Turn 16 verified the symbolic thresholds \(1+(h+1)/(k-2)\) and \(h\) for the stated projected inequalities with \(k=3h+8\). The graph-to-projection step was not formalized for arbitrary \(h\). The encodings of the 30 previously unresolved instances were not recovered, so none is reclassified here.

**What remains of the forcing approach.** There is a stronger certificate conditional on the minimum-obstruction inverse hypotheses. Let \(B=M^{-1}\ge0\), \(x>0\), and \(Mx=\mathbf1\). For a head \(v\), maximize \(B_{dv}/x_d=m\) over \(d\) and put \(z=mx-B_{\bullet v}\). Then \(m>0,\ z\ge0,\ z_d=0,\ Mz=m\mathbf1-e_v\). Consequently
\[
m\sum_i y_i-y_v=R_G(y)z.
\]
A nonzero \(G-v\) dual rules out \(d=v\), since the right side would then be nonpositive and the left side positive. Every \(G-d\) dual satisfies \(y_v\ge m\sum_i y_i\). For a nonzero common double-deletion dual, the same identity instead gives \(R_G(y)_v z_v\ge m\sum_i y_i>0\). **At reciprocal maximizing heads, the common dual therefore has strictly positive residual at both heads**, not the negative residual needed for cancellation. These results compiled in `CanonicalForcing` in turn 13.

Turns 14, 15, and 18 also compiled conditional bounds retaining the exact losses. In particular, if \(y,z,L,K\ge0\), \(y^\top(M+L)\le a e_d^\top\), and \((M+K)z\le b e_v\), then
\[
\max\{b y_v+y^\top Lz,\ a z_d+y^\top Kz\}
       +y^\top LBKz\le ab B_{dv}.
\]
`CrossDeletionBudget.mixed_private_bound` proves this using both inverse identities. I did not derive an incompatible lower bound on its left side. The final arbitrary-price reformulation in turn 19 did **not** compile and is not counted as a Lean result.

Thus adding a common double-deletion dual as an extra gluing row is ruled out as a rescue strategy. A proof by mutual forcing would still need a property specific to a minimum obstruction that compels the **two single-deletion cones** to cancel; mutual forcing itself does not.
