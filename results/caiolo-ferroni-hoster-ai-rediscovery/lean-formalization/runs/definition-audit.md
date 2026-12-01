{
  "faithful": true,
  "mismatches": [
    "Formal proof gap: Lean constructs Flats17 as a lattice of closed pairs. It does not construct a matroid M, prove that Flats17 is order-isomorphic to L(M), or identify flatRank with matroid rank. The concrete lattice does have these properties, by the argument below.",
    "Ranking encodes a weak rank, not necessarily a graded rank: it requires strict increase, not an increase of exactly one on covers. This matches the paper's weak-poset definition but does not by itself certify a matroid rank.",
    "dualChow specializes to the characteristic kernel and the bottom-to-top entry. It does not define the paper's arbitrary-kernel, all-interval Chow function. chow_inverse proves inversion of the program's own operator; it does not state its identification with the paper's reduced kernel.",
    "dualGamma always returns three rank-five coordinates, even when the input has another rank. Only rank_five_expansion requires top rank five. Gamma.poly reconstructs the Chow polynomial, not the gamma polynomial.",
    "Flags accepts arbitrary rank lists and uses weak inclusion. Repeated ranks can repeat an element, and an endpoint rank can select the endpoint. None of those inputs occurs in the gamma calculation.",
    "The final Lean theorem states negativity of the gamma quadratic's discriminant, not a root statement about a matroid polynomial."
  ],
  "notes": "The verdict is for the mathematical invariant actually evaluated at ranking17. Its poset, rank, flag counts, signs, and gamma coefficients agree with the paper. The distinction is between that agreement and what the file proves end to end in Lean."
}

### Side-by-side quotations

Paper formulas are transcribed with normalized typography; the Lean column quotes the relevant expressions.

| Paper | Lean |
|---|---|
| **§2.2, weak rank:** “If \(s<t\), then \(\rho_{st}>0\)” and “\(\rho_{st}=\rho_{sw}+\rho_{wt}\).” **§2.6, graded case:** “\(\rho_{st}\) is the length of a maximal chain in \([s,t]\).” | `rank : P → ℕ` · `bot_zero : rank ⊥ = 0` · `strict : StrictMono rank` |
| **Def. 2.8:** \(\chi=\mu\cdot\zeta^{\rm rev}=\zeta^{-1}\cdot\zeta^{\rm rev}\). **Def. 3.1:** the dual uses “the kernel \((\kappa^{\rm rev})^{\rm sgn}\)” and \(H_P^*(x)=H_{\hat0\hat1}^*(x)\). | `let v := s.1 + visit r i (b - s.1)`; `((-Polynomial.X : Pol) • v, v - s.2)`; `def dualChow (r : Ranking P) : Pol := chowRow r.rank (seed P) (r.rank ⊤) ⊤` |
| **§2.3 and Def. 2.4:** \(\bar\kappa_{st}=\kappa_{st}/(x-1)\) for \(s<t\), \(\bar\kappa_{ss}=-1\), and \(H=-(\bar\kappa)^{-1}\). | `minusReduced` returns `h i - (readState r h i).2`; `chowRow` returns `b i + (writeState r b i).2`; `chow_inverse` states `minusReduced r (chowRow r b) = b`. |
| **Def. 2.9:** “all chains \(\mathcal C\) in the open interval \((s,t)\)”; §2.6 gives \(\Psi_P=\sum_{S\subseteq[r-1]}\beta_P(S)m_S\). | `Layer`: `{x : P // x ≤ z ∧ ρ x = s}`. `Flags`: `[], _ => PUnit` and `s :: rs, z => Σ x : Layer ρ z s, Flags ρ rs x.val`. `flagCount`: `Nat.card (Flags r rs t)`. |
| **Thm. 4.9:** \(\displaystyle H_P^*(x)=\sum_{S\subseteq[r-2],\,S\ {\rm stable}}\beta_P([r-1]\setminus S)x^{\lvert S\rvert}(1+x)^{r-1-2\lvert S\rvert}\). | `ie s (fun t => f (i :: t)) - ie s f`; `⟨ie [4,3,2,1] f, ie [4,3,2] f + ie [4,3,1] f + ie [4,2,1] f, ie [4,2] f⟩`; `dualGamma` uses `gamma (fun rs => flagCount r.rank rs ⊤)`. |
| **Thm. 4.9, basis at \(r=5\):** \((1+x)^4,\ x(1+x)^2,\ x^2\). | `Polynomial.C g.g0 * (1 + Polynomial.X)^4 + Polynomial.C g.g1 * Polynomial.X * (1 + Polynomial.X)^2 + Polynomial.C g.g2 * Polynomial.X^2`; the theorem assumes `(hr : r.rank ⊤ = 5)`. |
| **§6.1, matroid specialization:** \(H_M^*(x):=H_{L(M)}^*(x)\), where \(L(M)\) is “its lattice of flats.” | `abbrev Flat := Closed (generator F K)`; `abbrev Flats17 := Flat F17 K17`; `exact if x.val = ⊤ then 5 else min 4 (wt F x.val)`; `familyRanking` packages `⟨flatRank F K, rank_bot F K hd, flatRank_strict F K p n hq hd⟩`. |

**Why the two-register polynomial agrees.** This can be checked independently of the numerical certificate and of the gamma expansion. Write \(A_i,B_i\) for the two components of `writeState` before rank \(i\). At \(i=\rho(t)\), put \(h(t)=\texttt{chowRow}(\rho,\texttt{seed},i)(t)\) and \(U(t)=h(t)-A_i(t)\). The `visit` at rank \(\rho(y)\) inserts \(U(y)\) once for each \(y\le t\). The first register propagates it by \(-x\) per rank; the second alternately adds and subtracts the successive `v` values. Thus, writing \(d=\rho(t)-\rho(y)\) in each summand,
\[
 U(t)=\mathbf1_{t=\bot}-\sum_{y<t}(-1)^d(1+x+\cdots+x^d)U(y),
 \qquad
 h(t)=\sum_{y\le t}(-x)^dU(y).
\]
The first is exactly the bottom-row recurrence for the paper’s **dual right augmented** \(F^*\) (Prop. 4.6). The second converts \(F^*\) to the **unaugmented** \(H^*\) (Prop. 4.7). So `dualChow` returns the right entry, with the right sign; it neither returns the augmented polynomial nor reverses the order on flats. On a bounded poset, rank differences recover precisely the paper’s additive weak interval rank.

**Why the flag counts agree.** Every list used by `gamma`, including every sublist generated by `ie`, is strictly decreasing with entries in \(\{1,2,3,4\}\). Starting at rank five, different ranks force every selected inclusion to be strict, and neither endpoint is selected. Reading the choices backwards gives exactly one increasing chain with that rank set. `PUnit` gives exactly one empty chain. Consequently `flagCount` is the flag **\(f\)** entry \(\alpha(T)\), and `ie` computes the flag **\(h\)** entry \(\beta(T)=\sum_{U\subseteq T}(-1)^{|T|-|U|}\alpha(U)\). The stable subsets of \(\{1,2,3\}\) are \(\varnothing,\{1\},\{2\},\{3\},\{1,3\}\). Taking their complements in **\(\{1,2,3,4\}\)** gives exactly the five lists in `gamma`, including `[4,2]` for the quadratic coordinate.

The numerical evaluator does not substitute assumed counts for actual flags. Below rank four, `low_flag_count` counts a choice of subspace and auxiliary subset by a Gaussian binomial times an ordinary binomial. At rank four, `hyperplane_flag_count` separates the \(q^{16}\) distinct blocks from the weight-four pairs not contained in any block. `common_block_weight` prevents a weight-four pair from being subtracted twice. `transport_gamma` uses these identities only on the lists for which they were proved.

**Why `Flats17` really is a matroid flat lattice.** This is the missing formal bridge, but it can be checked from the construction. Take as ground set the disjoint union of the one-dimensional \(F_{17}\)-subspaces of \(K_{17}^2\) and the auxiliary points of \(K_{17}\). These are precisely the atoms of the ambient product, and all are closed because they have weight one. Every closed pair is the join of its atoms: they already generate that pair in the ambient product. The order is componentwise inclusion; a join in the closed lattice takes the hull of the ambient join.

Now adjoin an atom outside a closed flat \(X\). If its rank is at most two, the ambient weight increases by one and the result is still closed. At rank three, the ambient join has weight four: it is either closed already or contained in a **unique** block, in which case its hull is that block. Both outcomes have `flatRank` four. At rank four, the only strictly larger closed flat is the rank-five top. Thus adjoining an outside atom always raises `flatRank` by exactly one. Every cover arises this way, since the larger flat is generated by its atoms. This proves both ordinary gradedness and the matroid exchange property: if an outside atom \(b\) lies below \(X\vee a\), then \(X<X\vee b\le X\vee a\), and the equal ranks force \(X\vee b=X\vee a\). The resulting simple matroid has exactly the stated flats and rank function—not merely the same flag numbers.

Finally, `Gamma.disc` is the discriminant of \(g(z)=g_0+g_1z+g_2z^2\), **not** of the quartic. The root implication is nevertheless valid: \(H(x)=(1+x)^4g(x/(1+x)^2)\) for \(x\ne-1\), and \(H(-1)=g_2\ne0\) here. The negative discriminant therefore excludes real zeros of this quartic. That implication and the matroid identification above are mathematical deductions, not conclusions stated by the final Lean theorem.
