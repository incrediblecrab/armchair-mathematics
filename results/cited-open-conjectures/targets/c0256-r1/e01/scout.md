**I know of no pre-paper counterexample.** Classical cyclic difference counting rules out the proposed no-empty-fiber construction at order 128 and, given the stated reduction to 32 odd masks, rules out order 64. At order 256, reflection reduces the two proposed branches to **12 and 32 odd masks**, respectively. I do not have an even-completion result for those masks. These are deductions from the definition, not claims about published classifications.

**Order 128 — the fiber condition alone forces \(|A|\le 64\).** Since \(0\notin A\), meeting every antipodal pair forces \(64\in A\). It also forces some \(x\in\{32,96\}\) into \(A\). Now \(x\) has order four and \(2x=64\in A\). Any three members of a coset of \(\langle x\rangle\) contain a run \(u,u+x,u+2x\) around that four-cycle. Such a run completes \(B_3(x,x,u)\). Thus each of the 32 cosets contributes at most two elements. Neither proposed 81-element case needs a SAT search.

**Order 64 — one interval argument excludes all 32 phases.** Dilate by the unit \(11\). On odd indices \(2j+1\), this sends \(j\) to \(11j+5\); since \(11\cdot3=1\bmod32\), the 11 missing indices become consecutive. The selected odd indices \(J\) therefore form a cyclic interval of length 21. Write \(E=\{k:2k\in A\}\subseteq\mathbb Z_{32}\); the target requires \(|E|=20\).

- For \(k=\pm1,\ldots,\pm4\), the set \(H=J\cap(J-k)\) has at least 17 elements. If \(k\in E\), choose \(b,b+k\in E\), possible since \(|E|>16\). Likewise choose \(j,j+b\in H\), since \(|H|>16\). Then \(2k,2b,2j+1\) generate a cube. This excludes eight indices from \(E\), in addition to zero.
- For each \(k=5,6,7,8\), the interval \(J\) contains a progression \(j,j+k,j+2k\). Hence \(E\) cannot contain both \(k\) and \(2k\): the generators would be \(2k,2k,2j+1\). The four pairs \((5,10),(6,12),(7,14),(8,16)\) are disjoint and avoid the nine previous exclusions.

Thus \(|E|\le 32-9-4=19\), one short in every phase.

**Order 256 — enumerate cyclic gaps before searching even completions.** The projected odd indices form a 42-element set \(J\subseteq\mathbb Z_{64}\), invariant under \(j\mapsto63-j\). In the \(x=2\) branch the 22 missing indices have gaps at most three. Their total deficit from 22 gaps of length three is two. A unique gap of length one must straddle one of the two reflection axes: two masks. Otherwise two length-two gaps are exchanged by reflection, since their midpoints are integral and the axes are half-integral. The gaps straddling the axes then have length three, with endpoints \((-2,1)\) and \((30,33)\). From 1 to 30 there are nine gaps of length three and one of length two: ten placements. That gives **12 masks**. In the \(x=4\) branch, each parity cycle has length 32 and must contain exactly 21 selected indices. Its missing indices have a unique length-two gap and ten length-three gaps. There are **32 placements** on the first cycle, and reflection determines the second.

For the remaining search, the classical **Schur-triple** test gives an independent exact certificate. Put \(L_a=A\cap(A-a)\). Then
\[
C(A)=\sum_{a\in A}\#\{(b,c)\in L_a^2:b+c\in L_a\}.
\]
Thus every link must be sum-free, **including doubles** \(b=c\). A useful equality-case control is the quotient pullback of \(\{1,3,4,5,7\}\subseteq\mathbb Z_8\): its link at 4 is the odds, and its link at each odd \(a\) is \(\{4,4-a\}\), all sum-free. Its pullbacks have exactly the conjectured density \(5/8\) and \(C(A)=0\); they are controls, not counterexamples.
