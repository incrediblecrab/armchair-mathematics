REPORT:

Neither `answer_P` nor `answer_notP` was proved. The strongest result from this line is that **uniformly random regular incidence hosts do not give counterexamples with high probability**, for any sequence of triangle-free regular factors. This holds even if the isomorphism type of the incidence host is chosen adversarially and only its two endpoint labelings are randomized. Adversarial *labelings* remain unresolved; the exact computations show that they can outperform random labelings.

**Random-host bound.** Write \(t=bD\), \(n=mb\), and \(q=n/t=m/D\). For all sufficiently large \(t\), independently uniformly relabeling the two sides of any fixed host gives
\[
\Pr\!\left[\max_{I,J\ \mathrm{independent}} e_B(I,J)
       \ge \frac{1}{18432}\,q\log t\right]\ge 1-2t^{-1/6}.
\]
This is an informal corollary of the Lean-checked counting lemmas and the triangle-free bound \(c_3=1/192\) from the research log, not a Lean theorem about `P`.

Here is the argument.

1. On \(E(B)\), let \(R\) and \(S\) be the graphs testing adjacency of left and right endpoints respectively. Each is triangle-free and \(t\)-regular: each of the \(D\) neighboring endpoints has exactly \(b\) preimages. Their union \(G\) has degrees between \(t\) and \(2t\). Its independence number is the maximum rectangle load: an independent family projects to independent sets on both sides, and all incidence edges in such a rectangle form an independent family. Also \(G\) is \(K_6\)-free: color each edge by a witnessing factor and apply \(R(3,3)=6\).
2. There is a deterministic rectangle bound \(\alpha(G)\ge t/q\). Use all \(m^2\) pairs of factor neighborhoods as rectangles; these neighborhoods are independent. Each incidence edge is counted \(D^2\) times, so the mean load is \(mbD^2/m^2=t/q\). If \(q<t^{1/3}\), this already exceeds \(q\log t\) for sufficiently large \(t\).
3. Suppose \(q\ge t^{1/3}\). Count ordered two-edge walks in \(R\) whose endpoints are adjacent in \(S\), and vice versa. There are \(nt^2\) ordered walks before testing closure in each direction. Conditional on the first factor’s labeling, a walk with distinct projected endpoints on the other side closes with probability \(D/(m-1)\); with coincident projections it cannot close. Every triangle of \(G\) contributes at least two closed walks: choose a witnessing color for each edge, take the two edges of the repeated color, and order their endpoints either way. Consequently its triangle count \(T\) satisfies
   \[
   \mathbb ET\le nt^2D/(m-1)\le 2nt^2/q.
   \]
   Markov’s inequality gives \(T\le nt^{2-1/6}\) except with probability at most \(2t^{-1/6}\). This argument applies conditional on any host isomorphism type, hence also to the uniform labeled simple regular host.
4. More generally, if \(T\le nt^{2-\varepsilon}\) for fixed \(0<\varepsilon\le1\), put \(p=t^{-1+\varepsilon/2}/4\) and \(L=4pt=t^{\varepsilon/2}\). For a \(p\)-sample \(U\), score it by
   \[
   F(U)=|U|-e(U)/L-T(U).
   \]
   Since \(e(G)\le nt\), its expected score is at least \(pn-p^2nt/L-p^3nt^{2-\varepsilon}=11pn/16\). Choose a maximum-score set of minimum cardinality. Deleting any \(v\) strictly lowers the score, so \(1-\deg_U(v)/L-T_U(v)>0\), where \(T_U(v)\) counts retained triangles through \(v\). Thus \(G[U]\) is triangle-free, has maximum degree below \(L\), and \(|U|\ge pn/2\).
5. For \(L\ge4\), the triangle-free bound gives \(\alpha(G[U])\ge c_3|U|\log L/L\): on \([2,L]\), \(\log x/x\) takes its minimum at \(L\); below average degree \(2\), the elementary bound \(|U|/(1+d(G[U]))\) is stronger. The latter follows by taking vertices that precede all their neighbors in a random ordering and applying Jensen’s inequality. Substitution yields
   \[
   \alpha(G)\ge \frac{c_3\varepsilon}{16}\,q\log t.
   \]
   Taking \(\varepsilon=1/6\) gives the claimed constant. Projecting the resulting independent set produces the overloaded rectangle; in this sparse case it need not be a pair of neighborhoods.

**What an adversarial host would have to do.** A failing sequence with \(\alpha=o(q\log t)\) must have \(T>nt^{2-\varepsilon}\) eventually for *every* fixed \(\varepsilon>0\), by steps 4–5. There are two further restrictions.

- For every \(x,y\), \(N_R(x)\cap N_S(y)\) is independent in both colors. Grouping the red-red-blue closed walks by an ordered red edge \(xy\) leaves at most \(\alpha\) choices for the third vertex. The opposite count has the same bound, so \(T\le nt\alpha\). In particular \(\alpha>t^{1-\varepsilon}\) eventually for every fixed \(\varepsilon>0\). Combined with \(\alpha=o(q\log t)\), this rules out **every** host in the regime \(m/D\le (bD)^{1-\delta}\) for fixed \(\delta>0\).
- Both factors must have many closed four-walks. Put \(W_i=\sum_{x,y}|N_i(x)\cap N_i(y)|^2\) and \(\eta_i=W_i/(mD^3)\le1\); the upper bound follows because each codegree is at most \(D\) and their sum is \(mD^2\). The lifted four-walk count is \(b^4W_i\): each lifted codegree is multiplied by \(b\), and each endpoint pair has \(b^2\) lifts. For either mixed closed-walk count \(M\), two Cauchy–Schwarz inequalities give
   \[
   M^2\le nt\,\|A_R A_S^\top\|_F^2
      =nt\,\langle A_R^\top A_R,A_S^\top A_S\rangle_F
      \le nt\,b^4\sqrt{W_1W_2}.
   \]
   Here the first factor \(nt\) is the number of ordered edges of the closing color. Hence \(T/(nt^2)\le(\eta_1\eta_2)^{1/4}\). A polynomial saving in **either** factor’s normalized four-walk count rules out a counterexample for every host.

**Exact finite audit.** For two Clebsch factors (\(m=16,D=5\)), the minimum, over **all** simple \(b\)-regular hosts, of the maximum independent-rectangle load is
\[
\boxed{\left\lceil25b/16\right\rceil+
       \mathbf 1_{\{3,7,14\}}(b)},\qquad 1\le b\le16.
\]
The ceiling is the neighborhood-rectangle mean bound. For the three exceptions, let \(A_i\) be the factor adjacency matrices and \(K\) the host incidence matrix. The Clebsch identity is \(A_i^2+2A_i=2J+3I\). If every rectangle has load at most \(k\), then \(A_1KA_2\le kJ\) entrywise. Multiplying on the right by the nonnegative \(A_2+2I\) gives \(10bJ+3A_1K\le7kJ\). For \(b=7,14\), every host column has peak neighborhood intersection at least \(\lceil5b/16\rceil=3,5\), respectively. For \(b=3\) the peak is at least two: every triple contains a nonadjacent pair, and every such pair has a common neighbor. This forces \(k\ge6,12,23\), respectively. The matching upper bounds were checked against **all** maximal independent sets of both factors. Turn 11 supplies witnesses for all \(b\) except \(4,13\); turn 13 supplies explicit row masks for those two. At \(b=1\) the optimum is two, whereas a uniform matching has load at least four with probability at least \(356400/437983\), by the exact second moment in turn 10.

For two \(C_5\) factors, exhaustive enumeration gave minima \(1,2,3,4,4\) and uniform-host means \(23/12,599/204,379/102,4,4\) for \(b=1,\ldots,5\). For two Petersen factors at \(b=1\), the exact counts of labeled matchings with loads \(2,3,4\) were \(7200,3228480,393120\). These are finite optimizations, not an unbounded-degree construction.

**Lean record.** The complete successful Lean texts are in turns **6** (`perm_edge_marginal`, `perm_weighted_edges`), **9** (`cross_energy`, `mixedMass_fourth_le`), **16** (`wedge_mass`, `closedWedges_average`, `two_color_average`), **18** (`pattern_alteration`, `pattern_local_alteration`), and **19** (`host_transport_closing`). In particular, the core averaging proof in turn 16, using its definitions `wedges`, `closedWedges` and its preceding `wedge_mass`, was:

```lean
theorem closedWedges_average {E Ω : Type*} [Fintype E] [Fintype Ω]
    (G : SimpleGraph E) (H : Ω → SimpleGraph E) (d M L : ℕ)
    (hd : ∀ x, (∑ y, if G.Adj x y then (1 : ℕ) else 0) = d)
    (hm : ∀ x y, M * (∑ w, if (H w).Adj x y then (1 : ℕ) else 0) ≤
      L * Fintype.card Ω) :
    M * (∑ w, closedWedges G (H w)) ≤ L * Fintype.card Ω * (Fintype.card E * d^2) := by
  classical
  unfold closedWedges
  rw [Finset.sum_comm, Finset.mul_sum, ← wedge_mass G d hd, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  have h (w : Ω) : (if (H w).Adj t.1 t.2 then wedges G t.1 t.2 else 0) =
      (if (H w).Adj t.1 t.2 then 1 else 0) * wedges G t.1 t.2 := by
    by_cases he : (H w).Adj t.1 t.2 <;> simp [he]
  simp only [h, ← Finset.sum_mul, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (hm t.1 t.2)
```

The remaining gap is specific: **high mixed-triangle count is necessary, but I could not turn it into a rectangle of size \(\Omega(q\log t)\) for every labeling, or construct labelings avoiding all such rectangles as \(t\to\infty\).** The random-labeling route is therefore ruled out as a high-probability counterexample strategy; the engineered-labeling route is still open.
