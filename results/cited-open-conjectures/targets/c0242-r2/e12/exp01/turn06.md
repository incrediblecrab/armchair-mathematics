REPORT:
**The hypothesis holds at \(n=8195\): the zero word is the only ternary relation with \(d_0=\cdots=d_4=0\).** Thus any profile with deficit at least four would satisfy \(F(k)=F(8195-k)\) everywhere. Combined with the reflection-symmetric exhaustion in the supplied research log, this establishes \(\Delta(8195)\le3\). It does not settle the conjecture for all \(n\).

Starting with the five forced zeros, I extended ternary prefixes at each prime cut \(r=8195-p\), keeping the first nonzero trit positive. The exact filter was
\[
\sum_{k=0}^{r}d_k(-1)^k\binom rk\bigl(1,k(r-k)\bigr)\equiv(0,0)\pmod p.
\]
It cannot discard an integer relation: for \(p>4097\), Lucas’s theorem reduces the original coefficients to these through \(r\) and to zero afterward. Across 462 cuts through \(r=4084\), long prime gaps produced many temporary survivors, but subsequent cuts eliminated them. The peak was 88,920,961 oriented prefixes at \(r=2604\), falling to 168,523 at 2614, 40 at 2622, and one at 2626. At 4084 only the zero prefix remained.

**Exact tail check:** I tested all \(3^{13}=1,594,323\) assignments on \(4085,\ldots,4097\), in both orientations, by matching 729 left sums against 2,187 negated right sums. Using the original integers \((-1)^k\binom{8195}{k}\), exactly **one** assignment made even the zeroth moment vanish: all thirteen trits zero. Its vector sum is \((0,0)\). No nonzero relation survived to the odd-moment completion step.
