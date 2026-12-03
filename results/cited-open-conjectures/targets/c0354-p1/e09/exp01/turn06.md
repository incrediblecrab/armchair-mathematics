REPORT:

**No counterexample exists at slack \(d=n-p-q=11\).** The layer bound and the finite branch search together certify that the best product is optimal for every positive \(p,q\) at this slack. This also settles slack 10: adding a free coordinate would double both a putative counterexample’s size and the best product count. The evidence favors the conjecture but does not settle it at larger slack.

**Exact cutoff.** In a fixed \((a,b)\) layer, the prefix witness forces two traces to share at least \(2a\) ones and \(2b\) zeros, including for self-pairs. The independently computed interior caps were \(M(11,2,2)=220\), \(M(11,2,4)=74\), \(M(11,2,6)=18\), and \(M(11,4,4)=14\); Katona’s theorem gives the axis caps. Grouping by \(j=5-a-b\) gave exactly
\[
(c_1,c_2,c_3,c_4,c_5)=(282,3796,28512,111168,245760).
\]
For \(R(q)=\sum_{j=1}^5 c_j/(q-4)^j\),
\[
R(299)=\frac{447130301774}{446827686875}>1,\qquad
R(300)=\frac{4425329869}{4438013248}<1.
\]
Thus **300 is the first integer cutoff for this bound**. For \(q\ge300\), the lower layers of any clique weigh less than \(B/2\), and one quintic contributes at most \(B/2\). The two-quintic edge bound from the research log excludes a strict win in the remaining case.

**Finite certificate.** By complementation and the paper’s \(p=1\) identity, it remained to check \(2\le p\le q\le299\). Upper-corner layer bounds against lower-corner product counts certified **43,347 of 44,551 pairs** in 1,104 rectangles. At the remaining 1,204 pairs, all 1,642 unresolved single-quintic branches passed the prefix-container bound. The 1,181 unresolved zero-quintic branches were certified together in **209 search nodes**, using layer caps, dominance splits, and 173 partitions into pairwise-incompatible classes. No branch was left unresolved. The deterministic turn-5 certificate transcript has SHA-256 `a1c1bcc1a5cbbd46cf73bab381949381263fb9b1102da53cece6df1f3ab2ed71`.

The near ties were genuine but not violations. At \((n,p,q)=(17,3,3)\), splits \(r=2,3\) both give **7,540**. Deleting the single type \(T(2,1)\) from split 2 removes exactly \(\binom32\binom33=3\) sets, leaving **7,537**, not a strict win.
