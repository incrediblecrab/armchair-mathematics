REPORT:

Neither `answer_P` nor `answer_notP` is established. Lean did verify that **arbitrary positive-integer blow-ups** satisfy the conjecture for two families with no internal layer edges: one offset per ordered pair of distinct layers over any finite abelian group, and two offsets per ordered pair over `ZMod 5`. The number of layers is arbitrary. In particular, the proposed five-layer deficit pattern is impossible: **every vertex has eight first neighbors and at least nine exact second neighbors**.

The complete compiling Lean texts are in turns 2 and 7, both with exit status 0. The principal declarations from turn 7 have these signatures:

```lean
theorem singleton_weighted (d : I → I → G)
    (hor : ∀ i j, i ≠ j → -d i j ≠ d j i) (w : I × G → ℕ) :
    ∃ v, (firstNeighbors (rel (single d)) v).sum w ≤
      (secondNeighbors (rel (single d)) v).sum w

theorem pair_weighted (F : I → I → Finset Five) (hdiag : ∀ i, F i i = ∅)
    (hn : ∀ i j, i ≠ j → (F i j).card = 2)
    (hor : ∀ i j, ∀ d ∈ F i j, -d ∉ F j i) (w : I × Five → ℕ) :
    ∃ v, (firstNeighbors (rel F) v).sum w ≤
      (secondNeighbors (rel F) v).sum w
```

**The competition bound.** Turn 2 verified `LayerCompetition.cross_count` and `min_three_layer_bound`. Let the root have \(a\ge b>0\) first neighbors in layers \(j,k\), respectively. Let \(d,f\) be the \(j\to k,k\to j\) degrees and \(t_j,t_k\) the off-home exact-second counts. Of the \(ad+bf\) arcs counted from those first neighbors into the opposite layer, at most \(ab\) join two first neighbors: each pair supports at most one direction. Every other arc ends at an exact second neighbor, counted at most \(a\) times in \(k\) or \(b\) times in \(j\). Hence
\[
ad+bf\le ab+a t_k+b t_j.
\]
This does not assume either cross direction is present.

For a minimum-degree root in three prime-cyclic layers without internal edges, let \(c,e\) be the respective return degrees and \(h\) the home exact-second count. Suppose \(c>0\). The return sumset avoids zero by asymmetry, so Cauchy–Davenport gives \(h\ge a+c-1\); likewise \(h\ge b+e-1\) if \(e>0\). If \(h<a+b\), then \(c\le b,\ e\le a\). Minimum degree gives \(c+d,e+f\ge a+b\), hence \(d\ge a,\ f\ge b\). Now \(t_j+t_k<b\) would give
\[
a^2+b^2\le ab+a t_k+b t_j<2ab,
\]
contradicting \((a-b)^2\ge0\). Thus \(t_j+t_k\ge b\), and \(h\ge a\) supplies the rest. The Lean lemma verifies the arithmetic implication from these bounds; it does not assert that every minimum-degree root has \(c>0\).

**Why arbitrary clone weights work.** For a fixed home layer \(i\), write \(t_j\) for the exact-second offset count in layer \(j\), and \(n\) for the uniform off-diagonal first count. Turn 7 verified `LayerTransfer.good_from_budget`: it suffices to show
\[
\sum_{j\ne i}(n-t_j)_+\le t_i
\]
for each \(i\). Indeed, choose \(i\) of maximum total vertex weight \(W_i\). Summing over all translates of the root counts each target vertex exactly once per applicable offset. The total off-home shortfall is therefore at most \(\sum_{j\ne i}(n-t_j)_+W_j\le t_iW_i\), which the home second neighbors supply. Some translate has nonnegative second-minus-first weight. For positive integer weights, `clone_cardinalities` turns this into the ordinary cardinality conclusion on the blow-up.

For \(n=1\), two distinct off-home targets \(j,k\) cannot both have zero exact seconds. Otherwise the path through \(k\) into \(j\) and the path through \(j\) into \(k\) must both land on the respective first neighbors. Their offset equations force \(d_{kj}=-d_{jk}\), contradicting asymmetry. The sole possible unit of deficit is covered by a two-step return through any other layer; its offset is nonzero by asymmetry.

For \(n=2\) over `ZMod 5`, any two two-element sets have a sumset of size at least three. Thus one return gives \(t_i\ge3\), and when there are at least two off-home layers, every \(t_j\ge1\). Write each first-offset pair as \(\{a_j,a_j+s_j\}\), with \(s_j\in\{1,2\}\). The finite lemma `aligned`, proved by kernel `decide`, says that if \(s_k=s_j\) and \(t_j=1\), then \(a_j-a_k\) must be a \(k\to j\) offset. Two deficient targets of the same step would therefore force opposite arcs. At most two targets are deficient, each by one. With just one off-home layer its deficit is at most two anyway. This proves the budget and, for five layers, the lower bound \(3+2\cdot4-2=9\).

**Further consequence, by argument rather than Lean.** The same budget extends to uniform width \(n\ge2\) over every prime cyclic group. With at least two layers, asymmetry gives \(p\ge2n+1\), and Cauchy–Davenport gives at least \(2n-1\) home seconds. With just one off-home layer this suffices. Otherwise fix a deficient off-home target \(j\), and write \(A_k=F_{ik}\). For every off-home \(k\ne j\),
\[
A_k+F_{kj}\subseteq A_j\cup T_j,
\]
where \(T_j\) is the exact-second offset set. The left side has at least \(2n-1\) elements; the right side has at most \(2n-1\) by deficiency. Thus \(t_j=n-1\), and **all these sumsets equal the same set** \(C_j=A_j\cup T_j\).

By Vosper’s theorem, since \(2n-1\le p-2\), the two summands are progressions of a common step, as is \(C_j\). The step is unique up to sign: translating an interval of length \(2\le m\le p-2\) by \(q\) positions removes \(\min(q,p-q,m,p-m)\) elements, so only shifts by \(\pm1\) remove exactly one. If three targets \(j,k,\ell\) were deficient, the common summand \(A_\ell\) would force \(C_j,C_k\) to have the same step up to sign. Fix that step \(s\). Then \(A_j,A_k,F_{jk},F_{kj}\) are all length-\(n\) progressions of step \(s\). Write \(a_j,a_k\) for the starts of \(A_j,A_k\). Since \(A_k\subseteq A_j+F_{jk}\), a length-\(n\) interval inside a length-\((2n-1)\) interval must start in its first \(n\) positions. Hence \(a_k-a_j\in F_{jk}\). Reversing \(j,k\) forces \(a_j-a_k\in F_{kj}\), impossible. So there are at most two unit deficits, covered by the home count.

The line is productive for uniform offset families. The obstruction to a general proof is precise: with unequal offset counts, deficiency no longer forces all competing sumsets to equal one common target set. Neither the progression argument nor the verified three-layer inequality supplies a budget for an arbitrary oriented graph.
