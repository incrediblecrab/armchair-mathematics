REPORT:

No counterexample exists in the \(L^tR^bL^t\) family. For all positive \(t,b,M\), the exact Littlewood–Richardson tableau count is
\[
F_{t,b}(M)=\binom{M+b-1}{b-1}.
\]
Thus \(F_{t,b}(1)=b\) and \(F_{t,b}(2)=b(b+1)/2\), independently of \(t\). The premise forces \(b=3\), giving the conjectured triangular law at every rank. At \(b=4\), cubic stretching appears, but the unit count is already four.

**Exact certificate.** The last row gives a bijection from the LR tableaux of shape \(M\nu/M\lambda\) and content \(M\mu\) to the weakly increasing words of length \(M\) on the \(b\) letters \(t+1,\ldots,t+b\). To see this, write \(j^a\) for \(a\) copies of letter \(j\). Row 1 is \(1^{M(b-1)}\). Rows \(2\le r\le t+1\) are forced to be \((r-1)^M r^{M(b-1)}\): only \(M\) smaller letters remain available, all equal to \(r-1\), and the ballot rule allows at most \(M(b-1)\) copies of \(r\) in that row.

Rows \(t+1,\ldots,t+b\) have the same left edge. Column strictness and the LR bound that entries in row \(r\) are at most \(r\) give exactly the row forms
\[
(r-1)^{k_r}r^{M\mu_r-k_r},\qquad
M=k_{t+1}\ge k_{t+2}\ge\cdots\ge k_{t+b}\ge k_{t+b+1}=0.
\]
Indeed, below row \(t+1\) only its first \(M\) columns can contain \(r-1\), and each such entry must sit above another such position in the next row if that position is to remain available. No further ballot constraint cuts down these choices: by the end of row \(r\) there are already \(M\mu_r-k_r\ge M\mu_{r+1}\) copies of \(r\), before any \(r+1\) is read. The intervening rows before the last are empty. Content therefore forces exactly \(k_r-k_{r+1}\) copies of \(r\) in the last row. These differences range over **all** weak compositions of \(M\) into \(b\) parts, proving the count.

For example, \(t=1,b=3\) gives \((\lambda,\mu,\nu)=((2,1,1,1,1,0),(3,3,2,1,0,0),(4,4,3,2,1,1))\). Its three unit tableaux have last entries \(2,3,4\); at scale two the six last rows are \(22,23,24,33,34,44\). This settles the proposed family, not the conjecture for arbitrary triples.
