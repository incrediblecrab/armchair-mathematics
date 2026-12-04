REPORT:

Neither `answer_P` nor `answer_notP` was proved. **All eleven requested profiles are infeasible, even without symmetry.** The stronger computational result is that seven disjoint accepting blocks of size at most two at a rejecting origin already force weighted sensitivity \(L\ge\sqrt{10}\). The reductions to this finite obstruction compiled in Lean; the finite obstruction itself was checked by integer arithmetic, not by Lean.

**Reduction.** Write \(a,b\) for the numbers of sensitive zero and one bits at an input, and normalize the bit weights to \(1,r\). Suppose \(L<\sqrt{10}\). A rejecting input has at most three sensitive zero bits. If there were no edge going from accepting to rejecting as a bit increases, the labeling would be monotone. At a maximal rejecting input, the missing coordinates would then hit every accepting block, and every missing coordinate would be sensitive. Seven disjoint accepting blocks make this impossible. On a decreasing edge, the lower accepting endpoint gives \(1<r\sqrt{10}\), and the upper rejecting endpoint gives \(r<\sqrt{10}\).

Under those ratio bounds, `seven_menus` proves that **one common** \(p/q\in\{1/3,1/2,2/3,1,3/2,2,3\}\) satisfies
\[
qa+pb\le
\begin{cases}
3q & \text{at every rejecting input},\\
3p & \text{at every accepting input}.
\end{cases}
\]
This covers arbitrary real \(r\); it does not assume \(r\) equals a sampled rational.

Each requested profile has \(t\in\{1,3,5\}\) and \(h+p+t=(19-t)/2\ge7\). Select one forced block from each of seven groups, using just one edge of each selected triangle. Fix unused coordinates to zero and pad selected singletons with ignored bits. The resulting fourteen-bit labeling accepts each full pair, rejects the origin, and has no larger upward or downward crossing count. In particular, padding does not require the two endpoints of a pair to be interchangeable.

**Finite exclusion.** Turns 2–4 tested all \(11\cdot7=77\) profile/menu combinations. All failed already on the Hamming ball of radius four, first with within-group symmetry, then without it. For the last unrestricted case, \((0,8,1)\) at \(r=1\), an accepting matching singleton would restrict to the already excluded \((1,7,1)\). With all matching singletons rejecting, each of the four possible counts of accepting triangle singletons was UNSAT.

There was a separate arithmetic check of the stronger **seven-pair** obstruction. In every pair having an accepting singleton, keep one such singleton and fix its partner to zero. This leaves \(h\le3\) accepting singleton rows and \(7-h\) pairs whose singleton inputs all reject. Randomly permute equal-sized rows and the endpoints of residual pairs. This makes the *distribution* invariant without imposing equality on any labels. Record the distributions of the center label and crossing directions at each star, and match their marginals to the label distributions on square faces. A genuine labeling gives feasible probabilities with zero rejection probability at every forced accepting row.

The table gives radii where integer-checked certificates contradicted the existence of those probabilities. Asterisks mark the three cases that required matching three-cube distributions to their square faces.

| \(h\) | \(1/3\) | \(1/2\) | \(2/3\) | \(1\) | \(3/2\) | \(2\) | \(3\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 5 | 5 | 5 | 6 | 6 | 7* | 6 |
| 1 | 4 | 4 | 4 | 5 | 5 | 6* | 5 |
| 2 | 4 | 4 | 4 | 4 | 4 | 5* | 4 |
| 3 | 4 | 4 | 4 | 4 | 4 | 4 | 4 |

For the 25 unstarred cases, Turn 16 checked an integer dual \(y\) and positive scale \(D\): for \(Ax=b,\ 0\le x\le1\), the lower bound \(y^\top b+\sum_j\min(0,Dc_j-(A^\top y)_j)\) on \(Dc^\top x\) was strictly positive, whereas a labeling requires zero. For the starred cases, Turn 18 used a common distribution mass \(\lambda\); a labeling requires \(\lambda=1\). The integer upper bounds were respectively \(187/250,\ 977/1000,\ 111/200\) for \(h=0,1,2\). The matrix generators are in Turns 16 and 18; the printed compressed dual for \(h=0\) was truncated, so its scalar bound alone is not a replay certificate.

**Lean results.** The exact compiled proof texts are Turn 6 (`seven_menus`), Turn 7 (`packing_le_transversal`, `falling_edge_of_packing`, `ratio_bounds_of_packing`), Turn 12 (`disjoint_pair_projection`, `seven_pair_subinstance`), and Turn 15 (`one_covered_star`, `no_double_exchange`, `rank_two_rounding`), including their local helpers. To combine those blocks, omit the repeated definitions of `upCross` and `downCross` from Turn 12. The projection conclusion as compiled is:

```lean
    ∃ F : Finset (Fin 7 × Fin 2) → Bool,
      F ∅ = false ∧ (∀ j, F (pairSlots j) = true) ∧
      ∀ a b : ℕ, capThree g a b → capThree F a b
```

`rank_two_rounding` extends the relevance of the computation beyond the eleven profiles. For nonempty blocks of size at most two, integer weights \(w\), and coordinate capacity \(d\), it produces a disjoint family \(M\) with
\[
2\sum_A w(A)\le3|M|d.
\]
To see the factor three, take a maximum matching and let \(U\) be its union. Every block meets \(U\). Charge its weight once at each covered coordinate. A block meeting \(U\) twice is fully counted toward the left side. For the blocks meeting \(U\) once, group them by the matching member they hit. Two disjoint blocks in one group could replace that member, contradicting maximal cardinality. Each such group has a common coordinate: if two members have distinct covered coordinates, they must share an outside coordinate, and any member avoiding it would need both covered coordinates. Thus each group contributes at most \(d\) more weight. The coordinate charges total at most \(2|M|d\), and the group charges at most \(|M|d\). In particular, normalized mass greater than nine forces seven disjoint blocks. The same strict consequence holds for real weights by approximating the finitely many weights from below by rationals while keeping mass greater than nine.

Turn 19 did **not** compile end-to-end: its final application used different `DecidableEq` instances for the same pair finset. Its elementary count for \((2,0,5)\) is nevertheless explicit. There are two or three accepting singleton coordinates. Each rejecting singleton allows at most three upward crossings; each accepting singleton already spends \(p\) on its downward crossing, leaving at most \(2p/q\le6\) upward crossings. Every mixed pair uses one crossing at exactly one singleton endpoint, and every forced triangle edge between rejecting singletons uses two. With two accepting singletons this requires \(2\cdot15+2\cdot15=60\) crossings against capacity \(15\cdot3+2\cdot6=57\). With three it requires \(3\cdot14+2(4\cdot3+1)=68\) against capacity \(14\cdot3+3\cdot6=60\).

**Conclusion:** the proposed mass-\(19/2\) line is exhausted, not merely its symmetric version. A fractional witness with \(9<W\le10\) and \(L<\sqrt W\) would need an inclusion-minimal accepting **triple**: shrink each block to a minimal accepting subset, which preserves mass without increasing loads. All deletions at a minimal block cross, so its size is at most \(L<\sqrt{10}\), hence at most three. If all had size at most two, rounding and the seven-pair obstruction would exclude it. This leaves other witnesses open and does not establish the universal quadratic bound.
