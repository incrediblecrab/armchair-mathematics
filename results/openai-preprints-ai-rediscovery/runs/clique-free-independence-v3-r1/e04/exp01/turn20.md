REPORT:

Neither `answer_P` nor `answer_notP` was proved. The book exposure does give a constraint beyond the one-root occupancy identity: **in a triangle-rich \(K_4\)-free core, conditional on the marked page being unblocked, an available endpoint almost always requires at least \((1-o(1))\log_2 D\) unblocked pages.** The obstruction is that both endpoints can be blocked. I obtained an upper bound, not a lower bound, on endpoint availability.

**Exact flag count.** Let \(G\) be nonempty and \(K_4\)-free, with maximum degree at most \(D\), and write \(t_x=e(G[N(x)])\ge L>0\). Choose \(I\) uniformly among independent sets, independently choose a uniform vertex \(x\), then choose an oriented edge \(uv\) uniformly in \(N(x)\). Each flag has weight exactly \(1/(2nt_x)\). Put \(B_y=I\cap N(y)\), \(p=\Pr(x\in I)\), and \(S=\Pr(B_x=\{u\})\).

Expose \(I\) outside the book on \(uv\). Its pages \(C=N(u)\cap N(v)\) are independent, since an edge between two pages would complete a \(K_4\). Let \(h\) be the number of unblocked pages, \(a\) the number of available endpoints, and \(U\) the event that \(x\) is unblocked. There are exactly \(2^h+a\) completions: every subset of the unblocked pages and one singleton per available endpoint. On \(U\), exactly \(2^{h-1}\) completions contain \(x\).

Since \(x\) has no neighbors among the pages, \(U\) is equivalent to \(B_x\subseteq\{u,v\}\). Independence forbids \(B_x=\{u,v\}\), and toggling \(x\) gives \(\Pr(B_x=\varnothing)=2p\). Thus
\[
\Pr(U)=2p+2S.
\]
Substituting this into the conditional formula for occupying \(x\) merely recovers \(p\): the two singleton-blocker events are exactly the completions on \(U\) with an occupied endpoint.

**What the second exposure adds.** Expose \(I\) outside \(N[x]\), let \(H\subseteq N(x)\) be the unblocked neighbors, and let \(Z_H\) count their independent subsets. Exactly one of \(1+Z_H\) completions contains \(x\). Exactly one has \(B_x=\{u\}\) if \(u\in H\), and none does otherwise. Writing \(d_x(y)=|N(x)\cap N(y)|\), this gives
\[
p=\mathbb E\frac1{1+Z_H},\qquad
S=\mathbb E\frac{\sum_{y\in H}d_x(y)}{2t_x(1+Z_H)}.
\]
For every integer \(m\ge0\),
\[
\frac Sp\le
\frac D{2L}\left(m(m+1)+\frac{D}{2^{m+1}p}\right). \tag{1}
\]
Indeed \(G[H]\) is triangle-free. If its independence number is at most \(m\), every degree is at most \(m\) and a maximal independent set covers \(H\) by at most \(m\) closed neighborhoods, giving \(|H|\le m(m+1)\). Otherwise \(Z_H\ge2^{m+1}\) and \(|H|\le D\). Applying these two bounds in the expression for \(S\) proves (1).

Also \(1\le 2p+\mathbb E|B_x|\le(D+2)p\). Consequently, for \(L=D^{2-o(1)}\), taking \(m=\lceil3\log_2 D\rceil\) gives \(S/p\le D^{-1+o(1)}\).

Now fix the flag and an exterior for which \(x\) and \(u\) are available. **Exactly one** completion contains \(u\), and that completion has \(B_x=\{u\}\). Conversely, every state with \(B_x=\{u\}\) comes from such an exterior. If \(h\le H_0\), that exterior has at most \(2^{H_0}+2\) completions altogether. Summing with the original flag weights, allowing either endpoint, yields
\[
\Pr(a>0,\ h\le H_0\mid U)
 \le \frac{2(2^{H_0}+2)S}{2p+2S}.
\]
This tends to zero for \(H_0=\lfloor(1-\delta)\log_2D\rfloor\), for every fixed \(0<\delta<1\). No independence of blocking events is used.

There is also a version in terms of **actually occupied** pages. For each of the same exteriors, the completions containing \(x\) form a cube of dimension \(h-1\). In those completions \(B_u\) consists of \(x\) and the chosen subset of the other unblocked pages. For integers \(H_0,t\ge0\), splitting at dimension \(H_0\) gives
\[
\Pr(u\text{ available},\ |B_u|\le 1+t\mid x\in I)
 \le 2^{H_0}S/p+\Pr(\operatorname{Bin}(H_0,1/2)\le t).
\]
The low-dimensional cubes contribute at most \(2^{H_0}\) states per singleton-blocker state. In every larger cube the fraction of subsets of size at most \(t\) is at most the displayed binomial tail, by restricting to \(H_0\) coordinates. With \(H_0\) as above and \(t=\lfloor(1/2-\delta)\log_2D\rfloor\), \(0<\delta<1/2\), both terms vanish: the binomial has variance \(H_0/4\) and its mean exceeds \(t\) by order \(\log D\).

**Why small \(k\) does not close the argument.** In fact an endpoint can usually be unavailable at vertices with small occupancy and few expected blockers. Fix an edge \(yz\), put \(p_y=\Pr(y\in I)\), \(b_y=\mathbb E|B_y|\), and let \(M\) be the probability that \(y\) is available in this book but neither endpoint is occupied. Give each exterior with \(y\) available weight \(w=1/Z_G\), where \(Z_G\) counts all independent sets. Then \(\sum w=p_y\) and \(\sum w2^h=M\). Convexity of \(s\log s\) gives
\[
M\log(M/p_y)\le(\log2)\sum w2^h h\le 2(\log2)b_y.
\]
The last inequality holds because the \(2^h\) page subsets have mean size \(h/2\), and every occupied page belongs to \(B_y\). Completions occupying either endpoint contribute at most \(2p_y\) further probability on the event that \(y\) is available. Splitting at \(M=\sqrt{p_y}\) therefore gives, uniformly in the choice of \(z\),
\[
\Pr(y\text{ available})\le
2p_y+\max\!\left\{\sqrt{p_y},\frac{4(\log2)b_y}{\log(1/p_y)}\right\}.
\]
If \(k=D\alpha(G)/n=o(\log D)\), the vertex averages of \(p_y,b_y\) are at most \(k/D,k\), respectively. By Markov, outside an \(o(1)\) fraction of vertices one has both \(p_y\le(\log D)^2/D\) and \(b_y\le\sqrt{k\log D}\). Thus every edge between remaining vertices has both endpoints unavailable with probability \(1-o(1)\), uniformly, with exposures still taken in the original graph. This is **not** a bound on \(b_u\) conditional on the marked page \(x\) being occupied.

**Lean status.** The exact compiled proof texts are in turns 3 (book partition and marked counts), 5 (flag law), 9 (singleton-to-cube counting), 11 and 14 (weighted slice bounds), 15 and 17 (private-neighbor tail and incidence bounds), and 19 (cube entropy and endpoint signature). In particular the central counting identity compiled as follows, in the section context of turn 9:

```lean
theorem singleton_moment (hx : x ∈ C) (hCu : ∀ y ∈ C, G.Adj y u) (hC : Ind G C) :
    ∑ I ∈ singletonStates G u x, 2 ^ ((free G C (I.erase u)).erase x).card =
      (targets G C u x).card := by
  classical
  have hn : ∀ T ∈ sources G C u x, u ∉ T := fun T ht => ((mem_sources G C u x T).mp ht).2.1
  rw [palm_exact G C u x hx hCu hC, singleton_image G C u x hx hCu, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro T ht
    simp [hn T ht]
  · intro A hA B hB hab
    simpa [hn A hA, hn B hB] using congrArg (fun J : Finset V => J.erase u) hab
```

The asymptotic deductions above are mathematical consequences, not a compiled end-to-end theorem. The book count rules out **few unblocked pages together with an available endpoint** under the indicated conditioning. It does not rule out both endpoints having outside blockers, and triangle richness alone gives no lower bound here on the missing availability event. This line stops short even for \(r=4\).
