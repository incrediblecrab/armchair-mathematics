**I have no certified counterexample to the endpoint conjecture.** Two parts of the proposed search can be ruled out exactly, before computing any cosines: all three \(m=8\) Lee graphs and every proposed \(2.A_n\) graph fail distance-regularity in shell 2. The exclusions below are direct counts, not results I am attributing to the cited literature.

**1. Quaternary Lee syndromes.** The relevant precedent is Hammons, Kumar, Calderbank, Sloane and Solé, *The \(\mathbb Z_4\)-linearity of Kerdock, Preparata, Goethals, and related codes* (1994). The useful construction is the Teichmüller-column parity check over a Galois ring of characteristic four. Deleting columns shortens the kernel code; its Lee coset graph is the Cayley graph on the **generated** syndrome subgroup. For \(m=7\), a useful filter is to count distinct character sums: a distance-regular graph of measured diameter \(d\) must have exactly \(d+1\) distinct eigenvalues. I do not know a result establishing regularity for these deletions.

For \(m=8\), write \(W\) for the deleted space and \(g_t=(1,(t,0))\). There is an affine line \(t+\mathbb F_4\) disjoint from \(W\): choose \(t\notin W+\mathbb F_4\). That sum is proper even for \(h=6\), since \(1\in W\cap\mathbb F_4\). Take \(\omega^2+\omega=1\) in \(\mathbb F_4\). The given Witt law yields
\[
g_t+g_{t+1}=-g_{t+\omega}-g_{t+\omega+1}.
\]
This shell-2 syndrome has at least four distinct shell-1 neighbors. In contrast, \(2g_t=(2,(0,t^2))\) has exactly two, \(g_t\) and \(-g_t\): any two steps reaching it must have equal field parameters, equal signs, and parameter square \(t^2\). Thus \(c_2\), the backward intersection number, is not constant. This exclusion is independent of the primitive polynomial.

**2. Generalized-polygon flags.** Tits’s *Buildings of Spherical Type and Finite BN-Pairs* (1974) is the relevant source for the chamber and Weyl-distance construction. Use the **unnormalized** chamber adjacency basis. For a simple reflection \(s\) with panel size \(q_s+1\),
\[
T_wT_s=
\begin{cases}
T_{ws},&\ell(ws)>\ell(w),\\
q_sT_{ws}+(q_s-1)T_w,&\ell(ws)<\ell(w).
\end{cases}
\]
A useful saving is that **one support BFS per union suffices for all proposed \(q\) of the same type**: every displayed coefficient on its branch is positive for \(q_s>1\), so the shells cannot change with thickness. Only the neighbor counts need reevaluation. As exact controls, \(U=\{s,t\}\) for \(H(q)\) gives the diameter-six array \(\{2q,q,q,q,q,q;1,1,1,1,1,2\}\); for the octagon the same union fails already in shell 1, with within-shell counts \(q-1\) and \(q^2-1\). Neither control settles the other unions. For a survivor, the shell tridiagonal matrix and a Sturm sequence suffice to certify the two score signs at its second-largest root without rounding.

**3. Schur double covers.** Schur’s double-cover construction supplies the key fact: a lift of a double transposition has order four, so an inverse-closed normal generator set containing one such lift contains **both** lifts over every double transposition. The following counts exhaust the nonempty proposed unions for \(n=11,12,13\). For a shell-2 element, count ordered two-generator factorizations; this is exactly its number of backward neighbors.

- **If 5-cycles are used**, put \(r=5\); **if only 3-cycles are used**, put \(r=3\). A product of lifts of two disjoint \(r\)-cycles has at most four factorizations: its support of size \(2r\) forces the two projected cycles, leaving two orders and at most two lift choices per order for a fixed endpoint. Instead take lifts of \((1\,\ldots\,r)\) and \((r\,\ldots\,2r-1)\). Their product projects to a \((2r-1)\)-cycle. Conjugating the factorization by powers of that product fixes the lifted endpoint but rotates the first factor’s support through \(2r-1\) distinct positions. Both endpoints are in shell 2, and \(2r-1>4\).
- **If double transpositions are used but 5-cycles are not**, an endpoint over four disjoint transpositions has exactly \(12\) factorizations: six ordered partitions into two pairs, with two lift choices each. Over a 5-cycle, the double-transposition contribution is instead exactly \(10\) per lift: the five choices of a pentagon reflection give the five projected ordered factorizations, each lifting twice. If 3-cycles are absent, this gives \(10\ne12\). If they are present, choose the 5-cycle lift obtained by multiplying two allowed 3-cycle lifts with one common point. Rotation gives at least five *additional* factorizations of that lift, hence at least \(15\ne12\).

The remaining leads are the \(m=7\) deletions and the other flag-relation unions. The exclusions narrow the search; they do not establish that the conjecture is true.
