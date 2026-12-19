REPORT:

The paired ternary construction with two shared relations is ruled out for **every** \(r=9a+7\), \(a\ge0\). Every profile and every mark gives \(N_{2r+1}(S)>0\). Since \(G\cong C_3^r\), \(D(G)=2r+1\), and \(|S|=4r+1\), this tests exactly the conjectured threshold at \(k=(2r+1)/3\). It does not settle the conjecture for other sequences.

**Exact base computation, \(r=7\).** For each unmarked relation, I tracked attainable pairs (selected length, tag sum). At site \(i\), a zero required difference permits lengths \(0,2,4\); a nonzero difference permits \(1,2,3\). Selecting length \(m\) adds tag \(mb_i\). Of the \(6435\cdot99463=640{,}044{,}405\) pairs of sorted tag multisets and two-dimensional relation spaces, only **216** lacked an unmarked 15-term zero sum. Up to symmetry these form one profile. Writing \(v=(1,0)\), \(w=(0,1)\), its tags and relation space are
\[
B=(0,0,0,w,-w,v,-v),\qquad R=\langle e_4+e_5,\ e_6+e_7\rangle
\]
with one-based indices. For its 28 unmarked terms, an indexed subset-count DP computed the number of 14-term subsequences of sum \(-z\) for every possible mark \(z\). The minimum over all \(3^7=2187\) marks was **12,489**, attained by 128 marks. Thus even the sole surviving unmarked profile fails as a counterexample.

**Why this covers all larger parameters.** Protect two sites with independent relation columns. If three other sites have tag sum zero, delete them. Any solution on the remainder lifts using the same relation and mark choice: at each deleted site, selecting two positive terms, one of each sign, or two negative terms realizes every required difference modulo 3. This restores six terms and adds zero total tag, exactly lifting the target from \(2(r-3)+1\) to \(2r+1\).

Enumeration of the nine tag points shows that a multiset without a zero-sum triple has at most eight terms: its support has at most four points, each occurring at most twice. Hence deletion always works for \(r\ge13\). At \(r=10\) the only exception, up to affine symmetry, has two copies each of \(0,v,w,v+w\) outside the protected sites. For all 81 ordered choices of the protected tags and all 1,023 nonzero relation-support masks, the exact DP found an unmarked 21-term zero sum: **82,863 cases, zero failures**. This closes the reduction to \(r=7\) without any assumption on the mark.
