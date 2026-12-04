REPORT: Neither `answer_P` nor `answer_notP` was proved. Two lemmas compiled without `sorry`: `high_blocker_overlap_cliqueFree` and `blocker_thinning_repair`. For a maximum independent set \(I\), put \(B_v=N(v)\cap I\). Call an edge \(uv\) outside \(I\) *good* if \(|B_u\cap B_v|>\frac{r-3}{r-2}\min(|B_u|,|B_v|)\). The first lemma shows that the good edges of a \(K_r\)-free graph form a \(K_{r-1}\)-free graph. The second gives a weighted bound for deleting one endpoint of each bad edge surviving random blocker selection.

**Combined consequence, not formalized end to end.** Assume the \(r-1\) case with constant \(0<c\le1/4\). For \(0<q\le1\), let \(A=\sum_{v\notin I}q^{|B_v|}\), and let \(L,H\) be the sums of \(q^{|B_u\cup B_v|}\) over bad and good edges outside \(I\), respectively. For \(A>0\),
\[
\alpha(G)\ \ge\
\frac{cA^2}{16q[2(A+L)+H]}\log\!\left(4+\frac{2H}{A+L}\right).
\]
Indeed, retain blocker labels at rate \(q\) and independently thin vertices at rate \(p=A/[4(A+L)]\). An independent set in the repaired graph can replace the retained members of \(I\). With \(s=4+2H/(A+L)\), exchange and the \(r-1\) bound give \(q\alpha(G)\ge(c\log s/s)(pA-p^2L-2p^2H/s)\). Each subtraction costs at most \(pA/4\).

**Remaining gap.** At \(q=1\), this forces \(L/n=D^{1-o(1)}\) in any \(D\)-regular counterexample sequence at the least failing \(r\): there are \(nD(1/2-o(1))\) edges outside \(I\), but \(\log(4+2H/(A+L))=o(\log D)\). Even for \(r=4\), no estimate shows that lowering \(q\) suppresses those bad edges without losing too much vertex mass \(A\). The next target is such a joint estimate, allowing separate retention probabilities for individual blockers as the compiled lemma does.
