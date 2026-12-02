REPORT:

**The ternary-word hypothesis is ruled out.** Every 33-letter word in the proposed construction contains a low-first blue \(\mathrm{AP}_{14}\). The red triangle obstruction works as intended: two successive red edges on increasing vertices have total increment \(2\bmod 3\), so their closing edge is blue.

Here is a certificate for every word. If any label occurs at least 14 times, those positions form a blue clique. Otherwise, cut immediately after the first label \(x\) reaches its seventh occurrence. At most six copies of \(x-1\) lie before the cut, and at most 13 copies of \(x+1\) occur anywhere. Thus at least \(33-7-6-13=7\) positions after the cut have label \(x\) or \(x-1\), all blue neighbours of all seven prefix \(x\)'s. Write those prefix positions as \(p_1<\cdots<p_7\) and choose seven such suffix positions \(q_1<\cdots<q_7\). Then \(p_1,q_7,p_2,q_6,\ldots,p_7,q_1\) is exactly the required blue traversal.

Exact counting with the first letter fixed to \(0\) certified all \(3^{32}=1{,}853{,}020{,}188{,}851{,}841\) words: \(965{,}650{,}819{,}178{,}481\) by a single-label clique and the rest by the cut. The minimum number of compatible suffix positions was **7** overall among words needing the cut and **9** among balanced words. Independent interval recursion gave maximum low-first blue path order **22** for \((012)^{11}\).

This excludes the entire proposed family, not unrestricted colourings. It gives no counterexample to Conjecture 4.13.
