REPORT:

**\(P\) remains undecided.** Both requested deletion identities compiled in Lean without `sorry`. The obstruction is to the proof method, not to \(P\): a uniform-root, one-step potential of the form
\[
\Phi(G)=\frac nd F\!\left(d,\frac{nT}{e^2}\right),\qquad F\in C^1,
\]
cannot both satisfy \(\Phi(G)\le 1+\mathbb E\Phi(G-N[v])\) on all \(K_4\)-free graphs and give the proposed logarithmic bound. This already fails at the single normalized triangle density \(nT/e^2=1/150\). The graph construction and the deduction below are mathematical arguments; the deletion identities, finite-step limit lemmas, and numerical inequalities are Lean-checked pieces, not an end-to-end Lean theorem about \(\Phi\).

### The deletion identities

Write \(t_x\) for the number of triangles through \(x\), and \(c_a\) for the codegree of an unordered edge \(a\). Turn 7 compiled the following Lean text, with `loss G p v` counting the \(p\)-cliques meeting \(N[v]\) and `through G p s` counting the \(p\)-cliques containing \(s\):

```lean
theorem triangle_deletion (hfree : G.CliqueFree 4) :
    (∑ v, loss G 3 v) + ∑ e ∈ G.cliqueFinset 2, (through G 3 e)^2 =
      ∑ x, through G 3 {x} * G.degree x := by
  simpa only [sq] using total_balance G (p := 3) (by decide)
    (fun _ hK => at_most_two G hK hfree)

theorem edge_deletion :
    (∑ v, loss G 2 v) + 3 * (G.cliqueFinset 3).card = ∑ x, (G.degree x)^2 := by
  have h := total_balance G (p := 2) le_rfl (fun K hK v =>
    (card_le_card (filter_subset (G.Adj v) K)).trans hK.card_eq.le)
  have he : (∑ e ∈ G.cliqueFinset 2, through G 2 e * through G 3 e) =
      ∑ e ∈ G.cliqueFinset 2, through G 3 e := by
    apply sum_congr rfl
    intro e he
    rw [through_same G (SimpleGraph.mem_cliqueFinset_iff.mp he), one_mul]
  simpa only [he, codegree_sum, through_edge_vertex, sq] using h
```

The counting reason is that the roots whose deletion hits a clique \(K\) of size at least two are exactly \(\bigcup_{x\in K}N(x)\); this union includes the vertices of \(K\) themselves. For an edge, its union size is the sum of endpoint degrees minus its codegree. Summing subtracts \(3T\). For a triangle in a \(K_4\)-free graph the triple intersection is empty, so inclusion-exclusion stops at pairs. Each edge \(a\) then contributes its codegree once for each of the \(c_a\) triangles containing it. This gives
\[
n\mathbb E\Delta e=\sum_x d_x^2-3T,\qquad
n\mathbb E\Delta T=\sum_x d_xt_x-\sum_a c_a^2.
\]

### Where the regular-state drift fails

Put \(Q=n/d,\ R=nT/e^2,\ \bar t=3T/n,\ \mu=3T/e\), with \(T>0\). For a root, set \(A=\Delta n,\ B=n\Delta e/e,\ C=n\Delta T/T\). The two identities give the scaled **linearized** relative drifts
\[
\begin{aligned}
q&=\mathbb E(B-2A)
   =-2-\mu+\frac{2\operatorname{Var}(d_x)}d,\\
\rho&=\mathbb E(2B-A-C)
   =\mu-1+\frac{4\operatorname{Var}(d_x)}d
      +\frac{3\operatorname{Var}(c_a)}{\mu}
      -\frac{3\operatorname{Cov}(d_x,t_x)}{\bar t}.
\end{aligned}
\]
Here edge variance uses a uniform unordered edge; vertex variance and covariance use a uniform vertex. In particular \(\rho\ge\mu-1\) at regular states, but the covariance has the opposite sign to the variance gains.

An explicit example makes **both** drifts negative. Give equal vertex mass to independent \(2b\)-blowups of \(K_3^{\square 40}\) and independent \(b\)-blowups of \(K_3^{\square 76}\), taking disjoint copies to equalize the masses. A clique in a Cartesian power lies in a single coordinate axis, so the graph is \(K_4\)-free. Its two types have \((d_x,t_x,c_a)=(160b,160b^2,2b)\) and \((152b,76b^2,b)\), respectively. Substitution gives
\[
q=-2-\frac{17}{13}b,\qquad \rho=-1-\frac{1421}{767}b.
\]
These signs also hold for the **actual expected changes** of \(Q\) and \(R\) after sufficiently many disjoint replications: the exact rootwise multipliers are \((1-A/n)^2/(1-B/n)\) and \((1-A/n)(1-C/n)/(1-B/n)^2\), respectively. Their derivatives in \(1/n\) at zero give the displayed drifts. No assumption about regularity of the residual graph is involved.

### A finite-step obstruction to a logarithmic potential

A stronger family makes \(\rho=0\) while \(q\) is negative of order \(d\), at the *same* \(R\) for arbitrarily large degrees. Here are the construction and the finite-step deduction.

Fix rational \(v\ge20\) and rational \(700\le H\le900\). Choose the scale \(s=\lfloor v\rfloor\) or \(\lfloor v\rfloor+1\) with probabilities giving mean \(v\). Write \(w=\operatorname{Var}(s)\le1/4\) and \(m=\mathbb E(s/v)^3\). At each scale give equal vertex mass to \(h=21\) and \(h=19\). For each \(h,s\), the component with parameter \(j\in\{1,15\}\) is the independent \(s\)-blowup of
\[
(K_{10,10,10})^{\square j}\ \square\ K_3^{\square\,10(h-j)}.
\]
Every triangle lies along one coordinate and every edge has codegree \(s\) or \(10s\). Counting edges along each coordinate gives its degree \(D\), incident triangles \(t\), and half-sum of squared incident edge codegrees \(k_2\):
\[
D=20hs,\qquad t=(10h+90j)s^2,\qquad
k_2=(10h+990j)s^3=11st-100hs^3.
\]

Choose the mixture by setting
\[
q=-2+\frac{(400-H)v}{200}+\frac{802w}{v},
\qquad
g=\frac{93v+3+2q-6000mv/H}{120v}.
\]
For \(h=21,19\) respectively take \(g_h=g,1-g\). Mix \(j=1,15\) so its conditional mean is
\[
J_{h,s}=\frac{2Hg_h(v/s)^2-10h}{90};
\]
the conditional probability of \(15\) is \((J_{h,s}-1)/14\). These are genuine rational weights: \(s/v,v/s\in[20/21,21/20]\), hence \(4/5\le m\le6/5\), and Turn 18 proved the bounds
\[
-2-5v/2\le q\le-v,\qquad 1/2<g<3/4,\qquad 1<J_{h,s}<15.
\]
Clearing denominators of each vertex weight divided by its component order realizes the weights by whole finite components.

By construction \(\mathbb E[t\mid h,s]=2Hg_hv^2\). Thus \(d=400v,\ \bar t=Hv^2,\ R=H/120000\). Also
\(\mathbb E D^2=160400(v^2+w)\),
\(\mathbb E(Dt)=(380+40g)Hv^3\), and
\(\mathbb E k_2=(11H-2000m)v^3\).
The deletion identities now give
\[
\mathbb EA=400v+1,\quad
\mathbb EB=\frac{2(160400(v^2+w)-Hv^2)}{400v},\quad
\mathbb EC=3\big((369+40g)v+2000mv/H\big).
\]
Consequently \(\mathbb E(B-2A)=q\) and \(\mathbb E(2B-A-C)=0\), exactly (`BookDeletionProfile.neutral_density`, Turn 18).

To see why a ratio remainder cannot repair the potential, fix \(H\), put \(R_0=H/120000\), and write \(f(v)=F(400v,R_0)\). Replicate the graph while holding \(v,H\) fixed. For \(u=1/n\), the exact residual values of \(Q\), \(v\), and \(R\) are
\[
Q\frac{(1-Au)^2}{1-Bu},\qquad
v\frac{1-Bu}{1-Au},\qquad
R_0\frac{(1-Au)(1-Cu)}{(1-Bu)^2}.
\]
Divide the proposed one-step inequality by \(Q\); its additive allowance is then \(400vu\). Subtract the initial normalized potential, divide by \(u\), and let \(u\downarrow0\) along the replications. The coefficient of \(\partial_R F\) vanishes because \(\rho=0\). The resulting **necessary** inequality is
\[
-400v\ \le\ q f(v)-(400v+1+q)v f'(v).
\]
This inference starts from the actual finite-step recurrence, not a presumed sign for its remainder. Turn 13 compiled the corresponding `value_deriv`, `mean_value_deriv`, and `from_finite_steps`.

Since \(400v+1+q>0\) and \(q\le-v\), the inequality forces \(f'(v)<0\) whenever \(f(v)>400\) at a rational \(v\ge20\) (`MovingDeletionProfile.book_barrier`, Turn 19). By continuity of \(f,f'\), there is no real \(v>20\) with both \(f(v)>400\) and \(f'(v)>0\): those two strict inequalities would hold on an interval containing a rational. Hence
\[
F(400v,R_0)\le \max\{400,F(8000,R_0)\}\qquad(v\ge20).
\]
Indeed, if the bound failed at \(x\), take the last point of \([20,x]\) at which \(f\) was at most the bound. On the interval after that point \(f'\le0\), contradicting the increase. Turn 16 compiled this last-crossing argument for the simpler disconnected profile of Turn 9, with bound \(\max\{800/3,F(800,R_0)\}\).

The stronger construction also survives a **connectedness** restriction. Arrange the replicated components cyclically, grouping equal scales. In each component choose a vertex \(x_i\) and one small \(K_3\) coordinate; let \(Y_i\) be the other two parts in its blown-up coordinate triangle. Replace all edges \(x_iY_i\) by \(x_{i-1}Y_i\). Each component remains internally connected: a removed edge can be bypassed via a neighbor of \(x_i\) on a different axis and a twin of \(x_i\). The new edges connect the cycle. With at least three components, the only new triangles are \(x_{i-1}\) joined to an adjacent pair in \(Y_i\), exactly replacing those formerly using \(x_i\). The common neighbors of a new edge form an independent part, so no \(K_4\) arises. The edge-codegree multiset, \(n,e,T\) are unchanged; in particular every edge still has codegree at least \(d/420\).

Only the designated vertices can change degree or incident triangle count, by \(2(s_{i+1}-s_i)\) and \(s_{i+1}^2-s_i^2\), respectively. There are at most two nonzero changes because the scales were grouped. Thus the normalized moment errors vanish under replication. For fixed \(v,H\), degrees are bounded independently of replication, so there are only finitely many possible integer loss triples. Turn 19's `finite_step_limit` justifies the same derivative inequality with changing root-type frequencies: the weighted difference-quotient error is bounded by the sum of the absolute errors over that fixed finite set. The splice argument is not formalized; Turn 17 also checked small connected instances by exact enumeration.

**Scope.** Taking \(H=800\) gives \(R_0=1/150\). This ray even contains connected regular inputs of unbounded degree: the independent \(s\)-blowup of \(K_3^{\square50}\) has \(d=100s\) and \(R=1/150\). A bounded \(F(d,1/150)\) cannot supply \(c\log d\) there. This rules out the stated universal smooth one-step recurrence, not an adaptive root choice, a multi-step argument, or a method using additional graph structure. The obstructing graphs themselves are 3-colorable: sum the factor colors modulo three, and, for the splice, permute component palettes to give all \(x_i\) the same color. They therefore have \(\alpha\ge n/3\), not the small independence number needed to prove `answer_notP`. Neither requested answer theorem was proved.
