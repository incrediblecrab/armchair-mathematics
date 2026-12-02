REPORT:

**No counterexample exists in the proposed seven-marker family.** Every such sequence has \(N_{r+q}(S)>0\), for every dyadic \(q\ge4\) and every \(r=2hq\). This rules out the hypothesis, not counterexamples from other families.

**At \(q=4\), the exact search is exhaustive.** At \(r=8\), the numbers of normalized marker multisets with no 12-term zero sum, by number of markers from zero through seven, were
\[
1,\ 38,\ 515,\ 2062,\ 1641,\ 560,\ 160,\ \mathbf{0}.
\]
An independent indexed-subsequence computation tried all \(1024\) possible seventh terms for each of the 160 surviving six-marker prefixes. All \(163{,}840\) extensions had a 12-term zero sum; the smallest count among those extensions was 70.

Here is why rank eight suffices. Write \(Wp=\sum p_jw_j\), \(d=\mathrm{wt}(Wp)\), and let \(K\) be the subspace of masks with \(d\equiv |p|\pmod2\). In an obstruction, every \(p\in K\) must have \(\min(d,r-d)\le2\): otherwise the length fits and \(b=0,\ldots,d\) covers all four residues. Thus \(Wp\) differs from a constant word by an error of weight at most two. The error is linear on \(K\), since a sum of three errors has weight at most six and cannot equal the all-ones word. Its mean weight is strictly below two, so at most three coordinates are active.

If an even-weight marker word exists, XOR the first such word into every even-weight marker word. This preserves \(Wp\) on \(K\), and every resulting column is the image of a mask in \(K\). All columns are therefore constant outside the same three sites. Deleting \(r-8\) of those constant-region sites preserves \(d\bmod8\) and can only tighten the length and singleton bounds, so an obstruction would survive at rank eight. There, the singleton test restricts odd columns to weights \(1,7\); pairing an even column with the normalized zero column restricts it to weights \(0,2,8\). These are exactly the 44 word/residue choices used in the search.

**For every \(q\ge8\), the computed subset-sum bound extends to a proof.** Give each indexed marker the odd residue \(a=2c-1\pmod{2q}\). Split the markers into \(A,B\) according as their binary word has even or odd weight. Take the even subset sums of \(A\), and separately the even subset sums of \(B\) augmented by two auxiliary residues \(+1,-1\). The computed minimum sums of these two set sizes were 9 at \(q=8\) and 17 at \(q=16\).

In general their sizes sum to at least \(q+1\). Indeed, \(m\ge1\) odd residues have at least \(\min(q,\lceil m/2\rceil)\) even subset sums: each odd residue generates \(C_{2q}\), so each addition grows the subset-sum set by at least one until full. After \(m-1\) additions, the final even layer contains both the old evens and a translate of the old odds. Apply this bound to the two lists, whose lengths sum to \(2q+1\); if \(A\) is empty it contributes \(\{0\}\). Since there are only \(q\) even residues, some two sums add to \(q\bmod 2q\).

This gives real marker counts \(x_j\) and an auxiliary correction \(\delta\in\{0,\pm1\}\) with
\[
\sum_j(2c_j-1)x_j+\delta\equiv q\pmod{2q}.
\]
Writing \(X=\sum x_j\), the construction gives \(X\equiv d\equiv\delta\pmod2\). If \(d\le q-2\), take \(b=(d+\delta)/2\): the displayed congruence is exactly the doubled cyclic test, and the length fits because \(|q-X|\le q\le r-d\).

If \(d\ge q-1\), keep the marker parity mask and choose \(X=q\) for even \(d\), or \(X=q-1\) for odd \(d\). This is attainable: the minimum allowed count is at most seven, the maximum is at least \(2q-1-7\ge q\), and every intermediate count of the required parity occurs. Now \(|q-X|\le r-d\), and \(0\le b\le d\) covers every cyclic residue. In both cases the paper’s exact mask test has a feasible branch.
