REPORT:

**No counterexample.** For every \(t\ge2\), every tail with \(1\le r_4,\ldots,r_8\le4\), and every allowed gap profile, a rational tableau with \(z>x\) forces **at least four** integral base tableaux of the same content. Thus the proposed obstruction cannot occur at base coefficient three, even at a denominator larger than two.

The denominator check used the proposed doubled prefix. It ends with \(2t+1\) ones and \(2t+1\) twos, and its last row consists entirely of twos. Replacing the prefix by two straight rows of length \(2t+1\) preserves exactly its possible tails. This makes completion a rank-seven Horn feasibility test. For each of the 2,062 Horn inequalities, imposing its violation at an integral boundary gave an exact dual certificate for \(z-x\le0\) in the original fiber. So any rational witness with \(z>x\) would force a doubled completion.

For \(2\le t\le6\), the search found **16,244,364 minimal plantable tail-gap profiles** across 5,120 row-length choices. Every profile admitted at least two distinct base tails after the prefix \(1^t/1\,2^{t-1}/2\). Both tails also work after \(1^t/2^t/1\): the content is unchanged and the column condition below row three only relaxes. That gives four distinct tableaux. Increasing gaps preserves them. For \(t>6\), normalizing the content by subtracting \(t\) from its first two parts yielded **708,575 additional minimal profiles**; all had at least four base tableaux, and the largest new minimal \(t\) was 18.

**The bound four is sharp.** Take
\[
\lambda=(7,5,4,3,3,3,1,0),\quad
\mu=(6,6,5,2,2),\quad
\nu=(12,10,5,5,5,5,3,2).
\]
The exhaustive base group consists of either prefix `11111/12222/2` or `11111/22222/1` followed by either tail `23/34/45/33/35` or `33/44/55/23/33`. At scale two there are exactly ten tableaux: nine distinct pair sums and one outside tableau, `1111111111/1222222222/22/1333/3444/4555/2333/3335`, with \((x,z)=(1,2)\).

The separator therefore works, but not with the required base count in this family. This supports the conjecture without proving it or excluding other obstructions.
