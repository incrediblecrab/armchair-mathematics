REPORT:

**Neither `answer_P` nor `answer_notP` is proved.** The exact search exhausted both requested \(A_4\)-actions. Every invariant oriented graph in both families, and every blow-up obtained by replacing its vertices with nonempty independent clone sets, has a vertex with at least as many second as first out-neighbors. The **censuses are exact computations, not Lean enumerations**; the reductions that make their certificates sufficient compiled in Lean.

| \(A_4\)-orbit sizes | Named invariant oriented relations | Relations admitting strict positive weights |
|---|---:|---:|
| \(12,6,4\) | \(3^{17}=129,140,163\) | 0 |
| \(12,6,4,6\) | \(3^{30}=205,891,132,094,649\) | 0 |

**Why the search covers arbitrary weights.** Let \(M\) be `signedNeighbor`, and let \(Q_{ij}=\sum_{v\in O_j}M_{v_i,v}\). If \(w>0\) and \(Mw>0\), set \(A(v)=\sum_{g\in G}w(gv)\). This is constant on each orbit, and invariance gives
\[
(MA)(v)=\sum_{g\in G}(Mw)(gv)>0.
\]
Thus \(x_i=A(v_i)\) satisfies \(Qx>0\). Conversely, a strict quotient vector lifts by assigning \(x_i\) to every vertex of \(O_i\). A certificate \(y\ge0,\ y\ne0,\ y^\top U\le0\) for any entrywise upper bound \(Q\le U\) therefore excludes strictness: otherwise \(0<y^\top Qx\le y^\top Ux\le0\). Clone multiplicities are positive vertex weights, so this also excludes every bad blow-up, without requiring the multiplicities to respect the action.

**Exact census.** For each orbit on ordered pairs whose reverse was distinct, the search chose forward, reverse, or neither. Self-reverse orbits were omitted. On 22 vertices the six unordered blocks had \(81,729,81,3,9,1\) states. Right translations on the regular orbit reduced the 729 colorings of the regular-to-six-point block to 87 representatives, preserving the counts by multiplicity. The search tested 15,411,789 representatives. The named counts by **minimum support of a quotient dual** were:

| Support 1 | Support 2 | Support 3 |
|---:|---:|---:|
| 126,516,519 | 2,536,998 | 86,646 |

On 28 vertices the search grouped assignments by their forward and reverse degrees in each block. To bound entry \(ij\), let \(d\) be its direct degree and let \(R_k\) consist of direct endpoints together with endpoints reached through orbit \(k\). For each partial assignment, compute the intersection \(L_k\) of the possible \(R_k\) and their minimum cardinality \(m_k\). Every completion satisfies
\[
Q_{ij}\le 2d-\max\!\left(\left|\bigcup_k L_k\right|,\ \max_k m_k\right).
\]
This counts endpoints, not paths: two intermediates reaching the same point do not earn two units. Bounds and dual tests used integer arithmetic. Of 11,854,080 cross-block degree profiles, 1,715,630 passed the first bound. After including the internal degrees, 9,362 profiles remained, representing 4,930,470,000 named assignments. Refinement excluded respectively **7,372,800; 4,324,219,200; 76,055,400; and 522,822,600** assignments after fixing zero, one, two, and three additional blocks. These counts sum to the entire remainder; no box survived.

**Lean results.** The exact source blocks that compiled are turns **6** (`CosetCensus`), **7** (`CosetDual`), **9** (`CosetBoxes`), **11** (`CosetProducts`), **14** (`CosetThreshold`), and **18** (`CosetStar`). In particular, `strict_iff` proves the averaging equivalence, `good_blowups_of_upper_dual` lifts an upper-matrix certificate to every surjective blow-up, and `upper_entry` proves the intersection/cardinality bound above. For unequal orbit sizes, `scaled_column` proves the normalization explicitly: if \(A_{ij}=\{g:v_i\to gv_j\}\) and \(T_{ij}=A_{ij}\cup\bigcup_k A_{ik}A_{kj}\), then
\[
2|A_{ij}|-|T_{ij}|=|\operatorname{Stab}(v_j)|\,Q_{ij}.
\]
It is the **target** stabilizer that scales the column. The compiled bridge from a search hit to the requested negative answer was:

```lean
theorem notP_of_quotient_gap [Nonempty V] (r : V → V → Prop) (hr : IsOriented r)
    (lab : V → I) (rep : I → V)
    (aut : ∀ (g : G) (v u : V), r (g • v) (g • u) ↔ r v u)
    (fixedLab : ∀ (g : G) (v : V), lab (g • v) = lab v)
    (orbit : ∀ v, ∃ g : G, g • rep (lab v) = v)
    (x : I → ℤ) (hx : ∀ i, 0 < x i)
    (hg : ∀ i, 0 < ∑ j, quotient r lab rep i j * x j) : ¬ P := by
  obtain ⟨w, hw, hg'⟩ :=
    (strict_iff r lab rep aut fixedLab orbit).mpr ⟨x, hx, hg⟩
  let z (u : V) := (w u).toNat
  have castZ (u : V) : (z u : ℤ) = w u := Int.toNat_of_nonneg (hw u).le
  apply notP_of_weighted_gap hr z
  · intro u
    have := castZ u
    have := hw u
    omega
  · intro i
    have gap := hg' i
    rw [weighted_row] at gap
    have h : (((secondNeighbors r i).sum z : ℕ) : ℤ) <
        (((firstNeighbors r i).sum z : ℕ) : ℤ) := by
      simpa only [Nat.cast_sum, castZ] using sub_pos.mp gap
    exact_mod_cast h
```

**A further exclusion from the same line.** The computation and a group-cancellation argument together exclude up to four independent regular orbits of any finite group when every ordered block has at most one group offset. This is a mixed computational and mathematical result, not an end-to-end Lean theorem.

To see where the exclusion comes from, first count just one endpoint in each reached block, including a return to the source block. This gives an upper matrix for each loopless directed template on the orbit labels. Of the 4,096 four-label templates, 3,969 had a binary dual, 12 more had a dual with maximum coefficient two, and 115 had explicit strict weights for the upper matrix. Those 115 were not counterexamples: the upper matrix can identify endpoints that the group law forces apart.

In fact, if \(i\leftrightarrow k\) and both point to \(j\), tightness in both direct blocks would give \(g_{ij}=g_{ik}g_{kj}\) and \(g_{kj}=g_{ki}g_{ij}\). Cancellation gives \(g_{ik}g_{ki}=1\), forbidden by orientation. There is a corresponding common-source constraint. Subtracting one in a set of entries meeting all such constraints still gives an upper bound whenever those entries really lose an endpoint identification. Every actual loss set contains an inclusion-minimal such set. The 115 templates had ten isomorphism classes; of 135 minimal sets across those classes, **134 gave a dual**. At order three the only initially strict template had five minimal sets, all excluded.

The last four-label case was a reciprocal hub with three leaves forming a directed cycle; all three forward leaf blocks had lost an identification. Index leaves modulo three. Write \(a_i,b_i,c_i\) for the offsets leaf-to-hub, hub-to-leaf, and leaf-to-next-leaf, and \(h,x_i\) for the weights. A strict leaf row requires
\[
x_i+s_i x_{i+2}<h,\qquad
s_i=\begin{cases}1&a_i b_{i+2}=c_i c_{i+1},\\2&\text{otherwise}.\end{cases}
\]
Indeed the self-return costs at least \(x_i\), the forward leaf block contributes at most zero, and the two displayed products reach the backward leaf block. The hub's self-return costs at least \(h\), so its strict row requires
\[
h<\sum_{i:\ b_{i+1}=b_i c_i}x_{i+1}.
\]
If equality of offsets fails at \(i\), that sum is at most \(x_i+x_{i+2}<h\). Hence \(b_{i+1}=b_i c_i\) for every \(i\). Now \(s_i=1\) would give \(a_i b_i c_i c_{i+1}=c_i c_{i+1}\), hence \(a_i b_i=1\), again forbidden. Summing the three leaf inequalities with \(s_i=2\) gives \(\sum_i x_i<h\), contrary to the hub inequality. This final contradiction is `CosetStar.last_star_impossible`.

**Limit.** Turn 19's stronger `independent_four` threshold statement did not compile: its final positive-path branch destructured `hp` and then tried to simplify using `hp`. I do not count it as a Lean result. The two specified \(A_4\)-actions are exhausted as counterexample searches. The cancellation argument also closes the single-offset regular case, but it does not control intersections of multiple offset products in general. No argument here extends the exclusion to arbitrary oriented graphs.
