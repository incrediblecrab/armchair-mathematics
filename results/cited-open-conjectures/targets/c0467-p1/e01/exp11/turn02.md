REPORT:

**Both search directions are ruled out for every parameter.** For a standalone lattice simplex, and for a standard order or chain polytope under poset automorphisms, \(\varphi[1]\) is the character of an explicit finite \(G\)-set. This excludes counterexamples in these families; it does not settle Conjecture 12.2 generally or exclude a nonsimplicial join with a simplex factor.

**Simplices.** Let \(v_0,\ldots,v_d\) be the height-one vertices. Every cone lattice point decomposes uniquely as \(b+\sum_i n_i v_i\), with \(n_i\in\mathbb Z_{\ge0}\) and \(b\) a lattice point of the half-open box \(\sum_i[0,1)v_i\). The decomposition commutes with vertex permutations. At \(g\), the nonnegative multiples contribute \(\prod_C(1-t^{|C|})^{-1}\), over vertex cycles \(C\), exactly canceling the homogeneous determinant. Thus \(\varphi_i\) permutes the box points of height \(i\), and \(\varphi[1]\) permutes the whole box.

All **520** graded comparisons for \(r\Delta_{s-1}\), \(1\le r\le8,\ 2\le s\le8\), over every vertex cycle type, agreed with direct Ehrhart counts. For \(4\Delta_3\) and a vertex 4-cycle \(g\), the box counts by height at \(1,g,g^2\) were respectively \((1,31,31,1)\), \((1,1,1,1)\), and \((1,3,3,1)\).

**Order and chain polytopes.** For a poset \(Q\), the \(g\)-fixed order-polytope lattice points are order-preserving labelings of the orbit poset \(Q/\langle g\rangle\). Its normalized volume is its linear-extension count \(e(Q/\langle g\rangle)\), since each linear extension gives one unimodular simplex. The homogeneous determinant contributes one factor \((1-t^{|C|})/(1-t)\) per cycle after canceling the fixed Ehrhart denominator. Hence
\[
\varphi[1](g)=e(Q/\langle g\rangle)\prod_C |C|.
\]

Here is a **single \(G\)-set** realizing those traces. Color each element by longest-chain height. In each linear extension take the maximal same-color runs, retaining the ordered sequence of run *sets* but forgetting order within each run. Decorate each run \(B\) by an ordered list of disjoint marked subsets, leaving an unmarked remainder; a marked subset \(D\) carries an integer from \(1\) to \(|D|-1\). Automorphisms transport the subsets and preserve their marks.

If \(B\) contains \(j\) cycles of \(g\) with lengths \(\ell_i\), it has exactly \(j!\prod_i\ell_i\) fixed decorations. Indeed, choosing the first marked subset gives the recurrence
\[
F(S)=1+\sum_{\varnothing\ne T\subseteq S}
\Bigl(\sum_{i\in T}\ell_i-1\Bigr)F(S\setminus T).
\]
Substitution of \(F(U)=|U|!\prod_{i\in U}\ell_i\) cancels every proper-subset term. In a fixed run pattern, ordering the cycles within each run arbitrarily gives exactly the quotient linear extensions with that pattern: equal-height elements are incomparable. Summing the decoration counts therefore gives precisely the displayed trace. The order-to-chain transfer \(y_u=x_u-\max(\{x_v:v\lessdot u\}\cup\{0\})\) is an equivariant lattice bijection on every dilate, so the same certificate applies to chain polytopes.

**Composite crown check.** For \(a_i,a_{i+1}<b_i\) modulo \(n\), direct fixed Ehrhart counts and decorated-run counts agreed. The cyclic orbit multiplicities below certify permutation characters, not just nonnegative traces.

| \(n\) | Traces of successive rotation powers, starting at identity | Orbit size : multiplicity |
|---|---|---|
| 4 | \(1088,16,64,16\) | \(1:16,\ 2:24,\ 4:256\) |
| 6 | \(2122752,36,324,3072,324,36\) | \(1:36,\ 2:144,\ 3:1012,\ 6:353232\) |

Every reflection had trace \(128\) for \(n=4\) and \(8704\) for \(n=6\). Increasing the rotation order or the simplex dilation cannot defeat these permutation models.
