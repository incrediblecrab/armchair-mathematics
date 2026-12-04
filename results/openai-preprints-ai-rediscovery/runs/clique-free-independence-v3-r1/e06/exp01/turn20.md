REPORT:

Neither `answer_P` nor `answer_notP` was proved. The derivative identity and the connected-exchange lemma both compiled in Lean. The thinning test also gave a negative result about the proposed mechanism: in a regular \(K_4\)-free graph, thinning can destroy **every old exchange** from a fixed maximum independent set \(I\) without making even one vertex of \(I\) essential. In the family below, with probability tending to one, **no vertex of \(I\) belongs to any new maximum set**. This does not refute the proposed bound on the *total* number of essential vertices.

**Derivative and exchanges.** Turn 6 contains the complete Lean proof text of the identity, ending with:

```lean
theorem essential_derivative_identity (W : Finset V) (p : ℝ) :
    p * deriv (sampleMean W (fun S => (rankOn G S : ℝ))) p =
      sampleMean W (fun S => ((essentialOn G S).card : ℝ)) p := by
  classical
  rw [sampleMean_derivative_identity]
  exact congrArg (fun f => sampleMean W f p) (funext (deletionSum_rankOn G))
```

Here `rankOn G S` is the maximum cardinality of an independent subset of \(S\), and `essentialOn G S` is the intersection of those attaining it. The proof first differentiates the finite Bernoulli sampling polynomial for an arbitrary set function. For rank, deleting \(v\) lowers the value by exactly one if every maximum set contains \(v\), and by zero otherwise.

Consequently, for \(D>2\), writing \(k=\alpha D/n\), the fraction of \([1/D,1/2]\) in logarithmic measure on which \(\mathbb E|C_p|\ge\varepsilon n/D\) is at most
\[
\frac{k}{\varepsilon\log(D/2)}.
\]
Indeed, the integral of \(\mathbb E|C_p|\,dp/p\) over that interval is \(a(1/2)-a(1/D)\le\alpha\). Thus a counterexample sequence with \(k=o(\log D)\) would have small expected intersection on almost all logarithmic scales.

The compiled exchange proofs are `exchange_perfect_matching` in turn 9 and `connected_exchange_of_omission` in turn 15. For maxima \(I,J\), every \(A\subseteq J\setminus I\) has at least \(|A|\) neighbors in \(I\setminus J\): otherwise replacing its neighbors by \(A\) enlarges \(I\). Hall's theorem and equality of the two side sizes give a perfect matching. It restricts to each connected component of the symmetric difference. Swapping one component preserves independence and cardinality, so the component containing any \(v\in I\setminus J\) gives the claimed connected exchange.

**What thinning does to a fixed maximum.** Over a finite field of order \(b\), take \(I\) to be the \(b^2\) affine points. Add two signed copies of each nonvertical line. Join points to incident signed lines, and join opposite-sign lines of the same slope. This graph has \(n=3b^2\), is \(2b\)-regular, and is 3-colorable by points, positive lines, and negative lines.

Its maximum sets are exactly \(I\) and the \(2^b\) choices of one whole sign class per slope. The Lean proofs of the upper bound and classification are in turns 13–14. The key is that for every shift \(h\), the map fixing points and sending a signed line \((s,t,\pm)\) to \((s+h,s(s+h)+t)\) is injective on independent sets: distinct vertices with the same image are adjacent. Thus \(\alpha=b^2\), and a maximum set fills every image for every shift. If it omits a point \(u\), using \(h=u_x-s\) forces it to contain a signed line through \(u\) of each slope \(s\). It therefore contains no point in any other column. Applying the same argument to a missing point in another column rules out the remaining points as well. A point-free maximum must take all \(b\) lines of one sign per slope. Each such exchange from \(I\) is connected: points in distinct columns share a nonvertical line, and points in the same column can be joined through another column.

Under half-thinning, the probability that *any* old outside maximum survives intact is exactly \((2^{1-b}-2^{-2b})^b\): each slope needs all \(b\) copies of at least one sign. At \(b=2\), exact enumeration in turn 7 gave probability \(9/128\) that all old exchanges were destroyed, some point survived, and **no** point belonged to a new optimum. The expected number of essential points was \(237/512\), versus \(829/512\) essential vertices in total.

**The disappearance of the point phase holds with high probability as \(b\) grows.** The deterministic certificate `sampled_purity_certificate` compiled in turn 17; `guard_expansion` and `unconditional_miss` compiled in turn 19. The following probabilistic deduction is informal, not an end-to-end Lean theorem.

Let \(A\) be the number of retained points. For slope \(s\), let \(X_s,Y_s\) be the retained counts of its two signs, and put \(M=\sum_s\max(X_s,Y_s)\), the best point-free size. Three conditions suffice: \(M\ge b^2/2\), \(M>A+4b\), and every point has at least \(b/8\) slopes for which **both** incident signed copies survive.

To see why, consider a candidate with \(t>0\) points and \(z\) lines. Its lines use at most one sign per slope; extend this choice arbitrarily to the unused slopes.

- If \(t<4b\) and \(b\ge264\), the points hit more than \(t\) retained lines of the chosen signs. Indeed, put \(d=b/8\), let \(L\) be the hit lines, and let \(c_l\) count candidate points on \(l\). Then \(e=\sum c_l\ge td\) by the both-sign condition, while \(\sum c_l^2\le t(t-1)+e\) because two points share at most one line. If \(|L|\le t\), expanding \(0\le\sum(c_l-d)^2\) gives \(t-1\ge d^2-d\), impossible for \(t<4b\). Dropping the points and taking the hit lines strictly improves the candidate.
- If \(t\ge4b\), then \(zt\le b^2(b-1)\). Indeed, over all \(b^2\) unsigned lines, \(\sum c_l=bt\) and \(\sum c_l^2\le t(t-1)+bt\), so \(\sum(c_l-t/b)^2\le t(b-1)\). Each of the \(z\) chosen lines contributes \((t/b)^2\). For \(t\le b^2/4\) this gives \(z<b^2/4\), hence \(t+z<M\). For \(t>b^2/4\) it gives \(z<4b\), hence \(t+z<A+4b<M\).

For each point the both-sign count is \(\mathrm{Bin}(b,1/4)\), so the probability that any point fails its condition is at most \(b^2e^{-b/32}\) by Chernoff and a union bound. Write \(q_b=4^{-b}\binom{2b}{b}\). Since \(X_s-Y_s\) has law \(\mathrm{Bin}(2b,1/2)-b\), summing its absolute deviation gives \(\mathbb E|X_s-Y_s|=bq_b\). Thus \(\mathbb EM=b^2/2+\delta\), where \(\delta=b^2q_b/2\ge b^{3/2}/4\); the bound on \(q_b\) follows by induction from \(q_1=1/2\) and \(q_{b+1}/q_b=(2b+1)/(2b+2)\). Changing one sampling bit changes \(M\) or \(M-A\) by at most one. For \(b\ge1024\), bounded differences on respectively \(2b^2\) and \(3b^2\) bits therefore gives total failure probability at most
\[
\eta_b=b^2e^{-b/32}+e^{-b/16}+e^{-b/96}.
\]
In particular, the expected number of old points belonging to **any** new optimum is at most \(b^2\eta_b=o(1)\).

The distinction from a counterexample to \(P\) is quantitative. On the good event, the essential vertices are precisely the retained lines on the strictly larger side of each untied slope. The unconditional expectation of that line statistic is exactly \(b^2/2\): per slope, the expected maximum is \(b/2+bq_b/2\), and the tie contribution is \(bq_b/2\) by sign-count symmetry. Hence \(\mathbb E|C_{1/2}|=b^2/2+O(b^2\eta_b)\), much **larger** than \(n/D=3b/2\). The fixed-maximum explanation fails because the essential vertices can move entirely outside that maximum. What remains unproved is a lower bound on their total mass across a positive fraction of scales in arbitrary \(K_r\)-free graphs.
