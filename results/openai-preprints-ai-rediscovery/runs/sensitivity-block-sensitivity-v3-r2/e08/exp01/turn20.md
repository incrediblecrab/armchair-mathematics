REPORT:

Neither `answer_P` nor `answer_notP` is proved. The strongest result from the projection argument is that **every Boolean function of sensitivity at most three has fractional block sensitivity at most nine at every input**, hence ordinary block sensitivity at most nine. This argument does not use SAT, fractional-matching half-integrality, or the earlier seven-pair computation. The projection and counting lemmas compiled in Lean; the deduction combining them is given below, not claimed as a compiled theorem about `Problem.sensitivity`.

More generally, all seven menus in the research log exclude packing mass \(W>9\). Only the \(r=2\) argument below uses the earlier, non-Lean-replayed seven-pair obstruction. Thus, with the supplied menu reduction, the interval \(9<W\le10\) cannot furnish a fractional counterexample. There is no reduction here from arbitrary sensitivity to these menus.

**Projection.** Write \(u(S),d(S)\) for the numbers of sensitive insertions and deletions. The menu is \(u+rd\le3\) at rejecting sets and \(u+rd\le3r\) at accepting sets. Take a minimum-dimension witness of packing mass \(W>9\) for a fixed menu. Shrink every row to an inclusion-minimal accepting subset. This preserves weight and can only decrease coordinate loads. Merge duplicate rows. Write \(h\) for the number of accepting singleton coordinates and \(m\) for the number of other coordinates. We have \(h\le3\) by the menu at the origin.

If \(i\) is a rejecting singleton and every supported row \(B\) not containing \(i\) has \(B+i\) accepting, fix \(i=1\). The new origin rejects. Each projected row \(B-i\) accepts: its lift is either \(B\) or \(B+i\). In particular it is nonempty. The weights and remaining load bounds are preserved, even if projected rows coincide. The menu is preserved because restriction only removes sensitive directions. This contradicts minimum dimension. Hence every one of the \(m\) coordinates is a rejecting extension of some supported minimal row.

At a minimal row of size \(j\), all \(j\) deletions cross, so the number of rejecting extensions is at most \(\lfloor r(3-j)\rfloor\). In particular minimal rows have size at most three and triples never obstruct projection. Also
\[
2W\le m+2h:
\]
price an accepting singleton coordinate at one and every other coordinate at one-half. Every accepting row costs at least one, and coordinate loads are at most one.

**Menus \(r<1\).** Only singletons can obstruct, each in at most one direction. Thus \(m\le h\) and \(2W\le3h\le9\). Turn 17 compiled the full stronger result `SmallRatio.fractional_bound`, with conclusion \(2W\le9\), for arbitrary input rows, nonnegative real weights, and integer menu parameters \(p<q\). Its proof uses induction on the coordinate finset, so does not assume a minimum witness in its statement.

**Menus \(1\le r<2\), including ordinary sensitivity three.** Make a graph on the \(m\) rejecting singleton coordinates, with edge \(ij\) precisely when \(\{i,j\}\) accepts. Let \(e\) be its edge count, \(D=2e\), and \(G\) the number of accepting pairs having one coordinate of each singleton type. A singleton has at most three rejecting extensions and a minimal pair has at most one. Projection and the singleton budgets give
\[
2m\le D+6h,\qquad hm\le G+3h,\qquad D+G\le3m.
\]
The last inequality sums the rise budgets at rejecting singletons.

The key radius-three inequality is
\[
m(2D+G)\le3m^2+8D+3G. \tag{1}
\]
To see it, let \(N_i,A_i\) be the accepting pair-neighbors of \(i\) among rejecting and accepting singleton coordinates respectively. Let \(Y_{ij},Z_{ij}\) be the directions of the two respective types that yield an accepting set on insertion into \(\{i,j\}\). Include the diagonal \(i=j\). Put
\[
L_i=2|N_i|+|A_i|,\quad
Q_{ij}=3[ij\text{ is an edge}]+|N_i\cap N_j|
       +2|N_i\setminus Y_{ij}|+|A_i\setminus Z_{ij}|.
\]
Then \(L_i+L_j\le6+Q_{ij}+Q_{ji}\). For an edge this follows from \(L_i,L_j\le6\). For a nonedge, cover \(N_i\cup N_j\) by \(Y_{ij}\) and the two missing-neighbor sets, count the common neighbors once more, and bound each of \(|A_i|,|A_j|\) by \(|Z_{ij}|\) plus its missing neighbors. Here \(|Y_{ij}|+|Z_{ij}|\le3\) because the pair rejects.

For fixed \(i\), the common-neighbor term sums to at most \(3|N_i|\), by the degree bound. Each \(k\in N_i\) can be missing from \(Y_{ij}\) for at most one \(j\), by the accepting minimal-pair budget at \(\{i,k\}\). Each \(s\in A_i\) can be missing from \(Z_{ij}\) for at most three \(j\): the accepting mixed pair \(\{i,s\}\) has at least one rejecting deletion, so at most \(\lfloor2r\rfloor\le3\) rejecting extensions. Consequently \(\sum_j Q_{ij}\le8|N_i|+3|A_i|\). Sum the symmetric inequality over ordered pairs and divide by two to obtain (1).

If \(h\le2\) and \(m+2h\ge19\), then \(m\ge15\). Substitute \(D\ge2m-6h\) and \(G\ge h(m-3)\) into \((2m-8)D+(m-3)G\le3m^2\). This gives
\[
(h+1)m^2-(18h+16)m+57h\le0.
\]
For \(h=0\) the left side is \(m(m-16)>0\); for \(h=1\) it is \(2m(m-17)+57>0\); for \(h=2\) it is \(3(m-15)^2+38(m-15)+9>0\). Thus \(2W\le m+2h\le18\).

If \(h=3\), then \(G\ge3m-9\) and \(D+G\le3m\), so \(e\le4\). Write \(E,T\) for the total pair and triple masses. These rows avoid all accepting singleton coordinates by inclusion-minimality, so \(2E+3T\le m\). Also \(E\le e\). It follows that
\[
3(E+T)\le m+E\le9+2e\le17.
\]
Adding singleton mass at most three still gives \(W<9\). This finishes the exclusion. For the ordinary sensitivity claim, translate any chosen input to the origin and complement the output if necessary. At \(r=1\) both operations preserve the menu, and the accepting rows are exactly the sensitive blocks at the chosen input.

**Menu \(r=2\).** Two accepting immediate predecessors force their join to accept, since otherwise two sensitive deletions would cost four at a rejecting input. Induction therefore shows that an accepting \(B\) stays accepting on the face obtained by adding any subset of its good extension directions. Every minimal triple is consequently a positive certificate: it has no bad extension directions.

For an accepting minimal pair \(B\), let \(D_B\) be its at most two bad directions. For any \(i\in D_B\), maximize a rejecting \(S\) containing \(B+i\) while avoiding \(D_B\setminus\{i\}\). Then \(S-i\) accepts by the face property. At \(S\) there is at most one accepting rise, since the deletion of \(i\) already costs two. Every missing coordinate not forbidden in the maximization is such a rise. Thus the complement of \(S\) hits every positive certificate, contains \(D_B\setminus\{i\}\), and has size at most \(|D_B|\).

If no pair has a bad direction, projection gives \(m\le4h\), hence \(W\le3h\le9\). Otherwise the cover just constructed gives \(T\le2\). Two more bounds force a contradiction:

1. There cannot be four vertex-disjoint odd cycles of minimal pairs. Restrict to their vertices and designate the two cycle-neighbors of each vertex. Every vertex has at least nine coordinates outside its own cycle. An accepting pair to an outside vertex uses a spare degree, of which there is at most one per vertex. For a rejecting cross-cycle pair \(ij\), at least one of the four designated neighbors must give a rejecting triple, since the pair allows only three accepting rises. The two designated incident edges at a vertex each have at most two bad directions. Counting charges at both ends therefore accounts for at most eight outside coordinates per vertex **on average**, apart from spare degrees. To reach nine, every vertex must use its spare degree. Thus the restricted pair graph is cubic. But a \(d\)-regular graph of this kind with at most \(b\) bad extensions per accepting pair has order at most \(2d+2b\): for a nonedge \(ij\), its two neighborhoods of size \(d\) have union covered by at most \(d\) accepting directions and the missing directions from its endpoints. Sum over ordered pairs, allowing a charge \(d\) for edges. Per vertex the edge charges sum to \(d^2\), common-neighbor charges to \(d^2\), and the missing-direction charges at both ends average at most \(2db\). Division by \(d\) gives the bound. Here it is ten, whereas four odd cycles require at least twelve vertices. These counting steps are `MenuCycle.saturated_rows` and `MenuRegular.cubic_menu_order`.
2. By half-integrality, an extreme maximum fractional graph matching consists of disjoint unit edges and odd cycles of half-edges. Indeed, after removing unit edges, the positive columns must be independent on tight vertex constraints, or a small two-sided perturbation is possible. A tree component has two slack leaves and too few tight constraints. A component containing a cycle must have exactly as many edges as vertices, all vertices tight and of degree at least two, hence is a cycle. An even cycle admits an alternating perturbation; on an odd cycle tightness gives weight one-half throughout. Rounding each odd cycle loses one-half. Using the earlier seven-pair obstruction, the rounded matching plus the \(h\) accepting singletons has size at most six. Hence \(h+E\le6+3/2\), and \(W>9\) would force \(T>3/2\). If \(h\ge2\), even three disjoint odd cycles are impossible: each of their at least nine vertices uses two pair-neighbors and must reject at least \(h-1\) mixed pairs. The accepting singletons allow only \(4h\) such rejections, and \(9(h-1)>4h\). Then \(h+E\le7\), forcing \(T>2\), already impossible.

It remains that \(h\le1\) and \(T>3/2\). Every obstructing pair has exactly two bad directions, since otherwise a one-coordinate cover would imply \(T\le1\). For either bad direction \(j\), use the cover constructed with the *other* direction as \(i\). This cover contains \(j\) and at most one additional coordinate. The triple load at \(j\) must therefore be at least \(T-1\). If nine distinct coordinates obstructed through pairs, their combined triple load would be at least \(9(T-1)>3T\), exceeding the total load of all triples. Thus at most eight do. Projection gives \(m\le4h+8\), whence \(W\le h+m/2\le7\). No SAT extension of the surviving templates is needed.

**Menu \(r=3\).** There is also a direct argument here independent of the seven-pair obstruction. For accepting \(B\), let \(U_B=\{i:f(B+i)=1\}\), including the coordinates already in \(B\). Along an accepting insertion edge this set is unchanged. In the corresponding square, two accepting immediate predecessors force acceptance at the top; and a rejecting intermediate vertex with an accepting deletion cannot have any accepting rise. These are precisely the two implications needed for invariance. Consequently every \(B\subseteq S\subseteq U_B\) accepts and has the same \(U\).

If \(U_A\ne U_B\), then
\[
|A\setminus U_B|+|B\setminus U_A|\ge2.
\]
Otherwise, after swapping rows if necessary, \(A\subseteq U_B\) and at most one bit of \(B\) lies outside \(U_A\). The accepting sets \(A\cup(B\cap U_A)\) and \(A\cup B\) then coincide or are adjacent, yet have different \(U\), contradicting invariance.

For each occurring \(U\), maximize a rejecting \(S\subseteq U\). The set \(H_U=U\setminus S\) has size at most three since all its coordinates are accepting rises at \(S\). It hits every accepting row with top \(U\), since otherwise that row lies inside \(S\) and the face property makes \(S\) accept. For a minimal row \(B\), put \(C_B=H_{U_B}\cup U_B^{\,c}\). The complement term has size at most six because \(B\) has at least one sensitive deletion. Thus \(|C_B|\le9\). For any two rows,
\[
|A\cap C_B|+|B\cap C_A|\ge2:
\]
use the two hits for equal tops, and the separation inequality for different tops. Multiplying by \(w_Aw_B\) and summing gives \(2W^2\le2\sum_A w_A|C_A|\le18W\), by the coordinate load constraints. Thus \(W\le9\).

**Lean and computation record.** The exhaustive \(r=1,h=1\) graph computation in Turn 2 found eight candidate graphs, all with 15 edges. Their doubled fractional pair bounds were 13, 14 and 15 with multiplicities 4, 3 and 1. Only five disjoint triangles survived the scalar mass test; pricing their vertices at one-half and the at most two remaining vertices at one-quarter covers every pair and triple for cost eight. Turn 7's \(r=3/2\) test rejected all 22 and 4 mass-candidate appearances for \(h=1,2\), respectively. Inequality (1) supersedes both enumerations. Turn 8 alone was inconclusive: four radius-three templates were UNSAT, one SAT, and ten exhausted their conflict budget. A SAT radius-three ball is not a full labeling.

The full unchanged Lean proof texts in the turn record that exited successfully are Turns **1** (`MenuProjection`), **6** (`MenuThree`, including `triple_packing_bound` when a minimal triple exists), **12** (`MenuCycle`), **14** (`MenuRegular`), **15** (`MenuBudget`), **17** (`SmallRatio`), and **18** (`MixedCharge`). For the \(r=2\) cover and load arguments, Turn 10 elaborated through `MenuTwo.blocker_load`; its failing final scalar lemma is proved in the successful Turn 12 as `MenuCycle.eight_blockers`. The all-rows \(r=3\) block in Turn 19 **did not compile cleanly**: line 187 has a trailing `tauto` after `simp` already closed the finset identity. The indicated edit is `by ext i; simp` in `face`; it was not rerun.

For direct reuse, the following is the standalone, compiled integer elimination lemma from Turn 18, in its original namespace. Its three substantive hypotheses are exactly the projection, singleton, and radius-three bounds above.

```lean
namespace MixedCharge

theorem mixed_dimension (h m D G : ℤ)
    (hh : 0 ≤ h) (hh2 : h ≤ 2)
    (hp : 2*m ≤ D+6*h) (hg : h*m ≤ G+3*h)
    (hc : m*(2*D+G) ≤ 3*m^2 + 8*D + 3*G) : m+2*h ≤ 18 := by
  by_contra! hbig
  have hm : 15 ≤ m := by omega
  have h₁ := mul_nonneg (show 0 ≤ 2*m-8 by omega) (show 0 ≤ D+6*h-2*m by omega)
  have h₂ := mul_nonneg (show 0 ≤ m-3 by omega) (show 0 ≤ G+3*h-h*m by omega)
  interval_cases h
  · nlinarith only [hc, h₁, h₂, mul_pos (show 0 < m by omega) (show 0 < m-16 by omega)]
  · nlinarith only [hc, h₁, h₂, mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ m-17 by omega)]
  · nlinarith only [hc, h₁, h₂, sq_nonneg (m-15), hm]

end MixedCharge
```

The fixed-menu search is exhausted as a source of a counterexample in this range. The obstacle to extending the proof is specific: at sensitivity four, minimal triples can themselves have rejecting extensions. Projection then charges coordinates to a triple family as well as a graph, and (1) no longer bounds all those charges.
