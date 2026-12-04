REPORT:

Neither `answer_P` nor `answer_notP` was proved. The restricted search has a negative result: **for every Boolean function of \(\mathbb F_2\)-degree at most four with \(s_0\le2\) and \(s_1\le4\), every fractional packing at a false input has weight \(q\le8\).** This rules out the proposed \(q>8\) witness on 15–21 active coordinates. It assumes neither symmetry nor a restriction on block sizes. The finite certificates and several general lemmas compiled separately; the restricted result below is a mathematical assembly of them, not an end-to-end Lean theorem.

**1. A low-influence coordinate has a tightly constrained derivative.** Delete inactive coordinates; projecting a sensitive block preserves sensitivity and cannot increase any surviving coordinate’s load. Write \(I_i=\Pr_x[f(x)\ne f(x^i)]\). Under side sensitivities \((u,v)\),
\[
\sum_i I_i\le \frac{2uv}{u+v}.
\]
Indeed, if \(D\) is the number of crossing edges divided by the number of vertices, counting at their false and true endpoints gives \(D\le u\Pr[f=0]\) and \(D\le v\Pr[f=1]\), while \(\sum_i I_i=2D\).

Here is the weight-gap argument needed below. A nonzero polynomial of degree at most \(d\) has density at least \(2^{-d}\): fix the variables outside a highest-degree monomial. Its coefficient survives on every resulting fiber, so each fiber contains a nonzero value. Moreover, density strictly below \(3\cdot2^{-d-1}\) forces the support to be an affine flat of codimension \(d\). To see this, induct on \(d\), with nonzero constants as the base case. Choose a maximal affine flat \(H\) on which the polynomial vanishes, and let \(r\) be its codimension. Every other coset \(H+t\) meets the support, since otherwise \(H\cup(H+t)\) would be a larger zero flat. Its restriction, translated back to \(H\), equals the restriction of the degree-\((d-1)\)-or-lower difference \(\Delta_t f\). The density on each such coset is therefore at least \(2^{1-d}\). If \(r\ge2\), the total density is at least \((1-2^{-r})2^{1-d}\ge3\cdot2^{-d-1}\), a contradiction. Thus \(H\) is a hyperplane. In affine coordinates with \(H=\{t=0\}\), write \(f=tg\); \(g\) has degree at most \(d-1\) and twice the density of \(f\). Induction gives the claimed flat.

For the quartic target, \(\sum I_i\le8/3\). Each active derivative has density at least \(1/8\), giving at most 21 active bits. With at least 15, some derivative has density below \(3/16\), since \(15(3/16)>8/3\). Its support is therefore an affine flat of codimension three. For a cubic with caps \((2,3)\), the corresponding figures are \(\sum I_i\le12/5\), at most nine active bits, and, if there are at least seven, a derivative of density below \(3/8\) supported on a flat of codimension two.

**2. The derivative flat gives a small address table.** Call the chosen coordinate the pivot, and write its derivative support as \(La=b\), retaining as address bits precisely the \(k\) coordinates with nonzero columns in \(L\). The remaining coordinates are exterior. At a marked address, the two pivot endpoints have opposite colors. Each of the \(k\) address directions leaves the flat, spending one crossing between the two layers. The pivot itself has already spent one crossing at each endpoint, so \(k\le u+v-2\). The rank of \(L\) gives the lower bound. Consequently \(k=3,4\) for the quartic and \(k=2,3\) for the cubic.

At most one crossing remains between the two marked endpoints after accounting for the address directions. An exterior flip stays marked; if it changed one endpoint color, it would change both, spending two crossings. Thus **each marked column is constant over the exterior cube** on either pivot layer. There is one marked address when \(k=\operatorname{rank}L\), and two otherwise. Two marks differ in at least two bits, since a weight-one kernel vector would give a zero column of \(L\). Translations and permutations used to encode these shapes do not impose symmetry on the function.

**3. Every cubic with caps \((2,3)\) has at most six active bits.** Suppose it had at least seven, and take the pivot above. Swap pivot layers so the first marked column has color zero on the stored layer. Every exterior column then has degree at most two: a pure exterior coefficient of degree three is independent of the address and vanishes on the zero column.

- **Two address bits.** After moving the mark to address zero, the four columns are \(0,a,b,c\). The mixed address difference \(a\oplus b\oplus c\) is affine in the exterior bits. Pointwise \(a\land b=0\), since the false mark already crosses the pivot. For \(h=a,b\), one layer spends an address crossing toward the mark, and both spend another if \(h\ne c\). At \(c\), exterior sensitivity is at most two: this is immediate at a false vertex, and at a true vertex at least one of \(a,b\) is false. These are precisely the constraints used by `CubicAddress64.two_address`. There are at most \(9-1-2=6\) exterior bits. Pad to six and permute any three allegedly active ones to positions \(0,1,2\); the certificate forbids all three being active.
- **Three address bits.** The two marks normalize to \(\{0,3\}\) or \(\{0,7\}\) in binary address notation. Both marked columns are constant. The parity of each eight-entry address row is the third address difference of a cubic, hence independent of the exterior assignment. There are at most \(9-1-3=5\) exterior bits. `CubicThreeAddress.exterior_at_most_two` checks the two mark shapes, constant marks, row parity, and both layers’ sensitivity caps. After padding and permutation it again forbids three active exterior bits. Exterior changes are identical on the two layers because the pivot derivative depends only on the address.

Thus there are at most \(1+k+2\le6\) active bits, contradicting the supposition.

**4. The fractional cover costs at most eight.** For the quartic, at an unmarked address the pivot layers coincide. `QuarticMarkedRow.frozen_marks_and_true_cap` checks that every true entry at such an address has an address crossing on at least one layer. Its exterior crossings are identical on both, so its exterior sensitivity is at most three. At a false entry the bound is two. A frozen marked column also makes every pure degree-four exterior coefficient vanish, by the same coefficient argument as for the cubic. Hence the fixed unmarked address gives a cubic with caps \((2,3)\), depending on a set \(A\) of at most six exterior bits.

Let \(D\) be the address bits and \(S\) the sensitive singleton coordinates at the false base. Give each coordinate price
\[
\mathbf1_D+\tfrac12\mathbf1_A+\tfrac12\mathbf1_S .
\]
A sensitive block meeting \(D\) costs at least one. A block missing \(D\) has the same effect as its intersection with \(A\), since the slice ignores the pivot and all other exterior bits. That intersection cannot be empty. If it is a singleton, its coordinate belongs to \(S\); otherwise it contains at least two half-price coordinates. This covers **every** sensitive block. Unit coordinate loads now give
\[
q\le |D|+\tfrac12(|A|+|S|)\le4+\tfrac12(6+2)=8.
\]
At a marked base it suffices to pay one for each address bit and the pivot: fixing those leaves a constant column, and the cost is at most five. Finally, for at most 14 active bits, paying one-half per active bit and another half per sensitive singleton already gives \(q\le(14+2)/2=8\).

**Lean record.** The full Lean text, including helper definitions, is in the successful blocks at turns **7** (`CubicAddress64.two_address`), **8** (`QuarticMarkedRow.frozen_marks_and_true_cap`), **10** (`CubicThreeAddress.exterior_at_most_two`), **12** (`MarkedPivot.crossing_account`, `frozen_if_one_spare`, `graph_exits`), **14** (`SingleMovingAddress.factor_address`), **15** (`AddressCover.fractional_bound`), **17** (`AddressANF.degree_drop`, `graph_of_minimum`), and **19** (`AsymmetricInfluence.two_sided`, `score_bound`, `gap_budget`, `quartic_pivot`, `cubic_pivot`). For example, the three-address certificate compiled with this exact theorem text in its turn-10 namespace:

```lean
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem exterior_at_most_two (f m : W)
    (shape : m = rep 9 ∨ m = rep 129)
    (marks : f &&& m = 0 ∨ f &&& m = (m ^^^ rep 1))
    (parity : byteParity f = 0 ∨ byteParity f = rep 1)
    (h₀ : fits f m) (h₁ : fits (f ^^^ m) m) :
    ¬ (e8 f ≠ 0 ∧ e16 f ≠ 0 ∧ e32 f ≠ 0) := by
  rcases shape with rfl | rfl <;>
    simp only [fits, four, e8, e16, e32, edge, byteParity, rep, tile64] at * <;>
    bv_decide (config := { timeout := 600 })
```

The earlier bit-vector attempts failed because the solver treated unreduced mask expressions as opaque, not because it found a Boolean-function witness. Explicit masks fixed that. What remains uncompiled is the transport from arbitrary `Fin n → Bool` tables through active-coordinate deletion, normalized addresses, and padded bit vectors into the cover theorem; there was no joint axiom audit. The restricted line therefore looks exhausted as a source of a \(q>8\) counterexample, but it does not decide the unrestricted proposition.
