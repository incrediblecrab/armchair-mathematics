REPORT:

**No counterexample. Both proposed omission families can be ruled out for every one-gap target with \(a,b\ge1\) and \(a+b<n\).** This eliminates the hypothesis, not the conjectured density bound for arbitrary families.

| Omission family | Exhaustive range | Parameter tuples with \(N>2^{n-a-b}\) | Rejected by adjacent omission pairs alone | Passed the intersection test |
|---|---:|---:|---:|---:|
| Separated omissions | \(3\le n\le512\) | 10,748,035,627 | 10,618,656,213 | 0 |
| Regional budgets | \(3\le n\le128\) | 59,204,552,613 | 59,198,095,389 | 0 |

The cyclic transfer calculation independently rejected all **31,892,395** strict regional size passes through \(n=36\). A sharp comparison uses all complements of singletons together with the full set. For \(n=7,\ B=\{0,2,3,4\}\), this family has exactly the benchmark size \(8\) and **zero** bad pairs. For \(n=8,\ B=\{0,2,3,4,5\}\), it has size \(9>8\), but exactly **eight ordered bad pairs**: the two members omitting \(i\) and \(i+4\bmod 8\), for each \(i\).

**Why the obstruction persists for all \(n\).** Write \(k=a+b,\ h=n-k,\ q=k+2,\ j=\lceil n/q\rceil\). Place \(j\) adjacent pairs of omissions around the cycle, the first point of each pair omitted by one member and the second by the other. If every intervening zero-run has length at most \(k\), their intersection cannot contain a translate of \(B\): a surviving translate would require either \(k+1\) consecutive zeros or an isolated omission at its hole.

Two size filters suffice. First, if only singletons from \(p\) positions can be omitted, strict size requires \(p\ge2^h\). But validity requires every difference from one fixed such position to the others to lie in \(C-C\), where \(C=B^c\), and \(|C-C|\le1+h(h-1)<2^h\). Second, writing \(V(L,t)=\sum_{i=0}^t\binom Li\), one has \(V(L,t)\le2^{L-k}\) for \(t\ge2,\ L\ge tq\). Indeed, \(V(2q,2)=2q^2+q+1\le2^{q+2}\). Splitting off \(q\) new positions gives
\[
V((t+1)q,t+1)-2^qV(tq,t)
\le \binom{tq}{t+1}-\binom{tq}{t}\binom q2\le0,
\]
and \(V(L,t)/2^L\) is nonincreasing in \(L\). Thus an effective total cap \(2\le r<j\) cannot beat the benchmark.

For **separated omissions**, it remains to consider effective caps \(r\ge j\), so \(\lfloor n/j\rfloor\ge d\). Start the adjacent pairs at \(\lfloor in/j\rfloor\), \(0\le i<j\). Each color meets the spacing constraint, and the longest zero-run is \(\lceil n/j\rceil-2\le k\). This is an explicit bad pair.

For **regional budgets**, again take \(r\ge j\). If the outside cap \(s\ge j\), the same witness works. Otherwise, pack the \(n-2j\) zeros into the earliest gaps, at most \(k\) per gap. An outside window of length up to
\[
W=2s+\min(n-2j,(s+1)k)
\]
then contains at most \(s\) omissions of each color. If its length \(L\) exceeds \(W\), then \(L\ge sq\) since \(n>(j-1)q\). For \(s\ge2\) the size filter gives \(N\le2^{n-L}V(L,s)\le2^h\). If \(j\ge s+2\), the stronger \(L\ge sq+k\) gives the same bound even for \(s=0,1\).

The remaining case has \(s\le1,\ j=s+1\), and \(L>W=n-2\): at most one point is inside. Apart from families of size at most two or the singleton case, this leaves one inside point \(0\), \(s=1\), and \(N=2n\). Validity would require every \(x\ne0\) to lie in at least two translates of \(C\) containing \(0\): if there is just one, omit \(\{0,x\}\) in one member and a singleton outside that translate in the other. Counting incidences therefore requires \(2(n-1)\le h(h-1)\), whereas strict size \(2n>2^h\) gives \(2(n-1)\ge2^h>h(h-1)\). This rules out the last case.
