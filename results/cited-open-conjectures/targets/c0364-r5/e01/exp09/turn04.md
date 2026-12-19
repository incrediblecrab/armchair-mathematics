REPORT:
**No counterexample was found.** Among 207,560,702 ordered five-row ribbon and target pairs with \(2\le b\le21\), \(b+c>3\), and \(2\le a_i\le b+1\), exactly 68,058 had \(F(1)=3\). Every one gave
\[
(F(0),\ldots,F(6))=(1,3,6,10,15,21,28).
\]
This certifies \(F(M)=\binom{M+2}{2}\) at **every** scale for those hits: stretched LR coefficients are polynomial in \(M\), and the interlacing-chain count has at most six free coordinates, so the degree is at most six. Of the hits, 29,070 had \(c=1\), 38,988 had \(c=b\), and none had \(1<c<b\).

The row cap does not miss longer ribbons at these \(b\). In a stretched LR tableau, let \(q\) count the non-1 entries of a row and \(p_j\) count the \(j\)'s in preceding rows. The ballot inequalities, summed over successive letters, give \(q\le p_1\); using the total of \(Mb\) twos also gives \(q\le Mb\). Thus a row longer than \(M(b+1)\) can be shortened to that length by deleting ones. Its first and last \(M\) entries stay unchanged, preserving both column overlaps, and afterward there are at least \(p_1+M(b+1)-q\ge M(b+1)\) accumulated ones, enough for every later ballot test. Reinserting the ones is inverse.

For an exact example beyond the cap, take \(a=(2,2,3,2,1005)\), giving \(\lambda=(1008,1007,1005,1004,0)\), \(\mu=(1005,4,4,1)\), and \(\nu=(1010,1009,1008,1006,1005)\). The only nonzero signed Jacobi–Trudi terms, with Kostka numbers counted by integer interlacing chains, are
\[
\begin{aligned}
F(1)&=K_{\mu,(1005,3,2,2,2)}-K_{\mu,(1005,4,3,2,0)}=4-1=3,\\
F(2)&=K_{2\mu,(2010,6,4,4,4)}-K_{2\mu,(2010,7,6,4,1)}=9-3=6.
\end{aligned}
\]
The five-row search therefore supports the conjecture rather than refuting it. It does not settle \(b>21\) in general or other skew shapes.
