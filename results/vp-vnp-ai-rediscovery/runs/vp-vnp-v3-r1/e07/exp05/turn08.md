REPORT:

Neither `answer_P` nor `answer_notP` is proved. The finite mixed-cut test succeeds: **over every field, the binary \(K_4\) edge-label tensor needs at least four products, even when each product chooses its own balanced cut.** The circuit conversion also gives an explicit bound of \(3s\,3^k\) gates for \(k\) blocks. Turn 7 had no local Lean errors in the conversion, the diagonal lower bound, or the path restriction; the combined file did not compile cleanly.

**Circuit conversion.** Mark each variable \(x_v\) by substituting \(x_vt_{b(v)}\), where \(b(v)\) is its block. Let \(p_S\) be the coefficient of \(\prod_{i\in S}t_i\). Then
\[
(pq)_S=\sum_{A\subseteq S}p_Aq_{S\setminus A}.
\]
Indeed, each tag in \(S\) has exponent one, so exactly one factor supplies it; neither factor supplies any tag outside \(S\). Variables contribute only to their singleton component, constants only to the empty component, and addition acts componentwise.

For each original multiplication gate and component \(S\), the construction uses one zero gate and at most \(2\cdot2^{|S|}\) gates to multiply and accumulate. Each product joins disjoint block sets; each addition joins equal block sets. The other gate types cost at most one gate per component. Since \(\sum_{S\subseteq[k]}2^{|S|}=3^k\), the total is at most \(3s\,3^k\), polynomial overhead for \(k=O(\log n)\). The output components share one circuit, as expressed by this turn-7 declaration:

```lean
theorem parts_of_computes [Fintype B] (b : V → B) {p : MvPolynomial V R} {s : ℕ}
    (hp : Computes p s) :
    ∃ L, Good b L ∧ L.length ≤ s * (3 * 3 ^ Fintype.card B) ∧ ∀ S, (S,part b p S) ∈ L := by
  obtain ⟨g,hg,t,ht,hout⟩ := rows_of_computes b hp
  obtain ⟨L,hL,hsize,hm⟩ := compile_rows hg
  exact ⟨L,hL,hsize,fun S => hout S ▸ hm t ht S⟩
```

For a set-multilinear output using every block, the full component is \(p\) itself (`setmultilinear_of_computes`). `Good.computes` shows that forgetting the block labels gives a circuit in the original `Computes` model, counting variables, constants, and zeros as gates.

**Mixed-cut lower bound.** Restrict each vertex label to a pair of bits, one repeated on its incident edges of the path \(1-2-3-4\), the other on its incident edges of \(3-1-4-2\). Agreement along the first spanning path forces all first bits equal; agreement along the second forces all second bits equal. Conversely, equal pairs satisfy every edge. Thus exactly four of the \(4^4\) restricted entries are one, forming the four-way diagonal of size four. `PairCut.path_restriction` verified this equivalence by `decide`.

For a diagonal of size \(d\), sum over the fourth index. The result is the three-way diagonal: each diagonal entry receives exactly one contribution, in every characteristic. Each balanced product becomes a single slice, regardless of its cut, because summing the fourth index turns the factor containing it into a one-variable factor.

The three-way diagonal needs at least \(d\) slices. For \(d>0\) the sum cannot be empty. Rotate coordinates so its first slice is \(a(i)b(j,k)\). Choose \(p\) with \(a(p)\ne0\), and subtract \(a(i)/a(p)\) times row \(p\) from each other row. If \(a=0\), choose any \(p\) and subtract nothing. Delete index \(p\) in all three coordinates. The chosen slice vanishes, and every remaining slice is still a slice: the row operation acts only on its factor containing \(i\). The diagonal becomes the size-\((d-1)\) diagonal, since row \(p\) was zero on the retained \(j,k\). Induction from \(d=0\) proves the bound. This is `CutSlice.diagonal_lower` and `PairCut.mixed_diagonal_lower` in turn 7.

Coordinate restriction preserves each product’s chosen cut, so the bound transfers to the original \(K_4\) tensor. Four is **exact for the restriction**: sum the four products \([i=j=t][k=l=t]\), one per label \(t\). No matching upper bound for the unrestricted tensor is asserted.

**Lean status and limit.** The final wrapper `PairCut.k4_mixed_lower` failed only in its positive `simp only` branch: simplification substituted equal indices before using the agreement hypothesis. After `rw [tot_restrict, h]`, the following replacement was not rerun:

```lean
    by_cases he : (i = j ∧ j = k) ∧ l = k
    · exact (if_pos ((path_restriction i j k l).mpr he)).trans (if_pos he).symm
    · exact (if_neg (mt (path_restriction i j k l).mp he)).trans (if_neg he).symm
```

Independently, supplied library l09 failed on `coeff d p` instead of `p.coeff d`, and l11 failed downstream. There was no clean whole-file build or axiom audit.

The remaining obstacle is asymptotic, not the wrapper. A coordinate restriction to a diagonal of size \(d\) needs \(d\) distinct labels **in every block**: if two labels collide in one block, changing just that index cannot turn a diagonal one into the required off-diagonal zero. With polynomially many variables per block, this diagonal-restriction argument alone can therefore certify only a polynomial lower bound. A superpolynomial bound against mixed balanced cuts remains missing.
