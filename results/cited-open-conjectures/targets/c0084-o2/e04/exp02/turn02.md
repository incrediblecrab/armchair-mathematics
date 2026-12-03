REPORT:

**No spherical affine \(C_2\) top in this family is a counterexample.** For every \(A\ge B\ge0\), zero defect at \(x\) already forces zero defect throughout \([x,w]\); the upward-neighbor hypothesis is unnecessary.

I computed the full Bruhat intervals for all **91 tops** \(w=t_{-(A,B)}w_0\) with \(A\le12\), using reduced-word subwords for interval membership and all single-letter deletions for downward reflection edges, including deletions leaving nonreduced words. Among **195,832** full-flag pairs \((w,x)\), **37,072** had zero defect. Taking the downward closure of the positive vertices along Bruhat covers reached **none** of those zeros. The proposed defect formula agreed at every vertex, across 24,479 cosets and 3,766 dominant-orbit pairs.

The exact count also settles the unbounded family. Write \(s=u+v\), \(r=u-v\), \(S=A+B\), \(H=A-B\), and \(\varepsilon=(s-H)\bmod 2\). The two axial lines through \((u,v)\) contribute \(4A-2K\) other lattice points, where \(K=(u-B)_++(v-B)_+\). On a diagonal with fixed sum or difference \(c\in\{s,r\}\), the other coordinate in sum–difference coordinates has parity \(c\). Its largest allowed value is \(\min(S-\varepsilon,2A-c)\), which is also the number of points on that line **excluding** the starting point. Thus the diagonals contribute \(4A-M\), with
\[
M=\max(H+\varepsilon,s)+\max(H+\varepsilon,r).
\]
Subtracting the quotient dimension \(4A+2B\) gives \(q=2(H-K)+2A-M\). By Lemma 6.1 this is the full-flag defect: lifting adds four to both degree and top length.

| Top parameters | Exact zero set among admissible dominant \((u,v)\) |
|---|---|
| \(A>B\ge1\) | \(u=A\) or \(s=S\) |
| \(A=B>0\) | \(u=A\), since \(q=2(A-u)\) |
| \(B=0\) | \(s\ge A-1\), since \(q=4\lfloor(A-s)/2\rfloor\) |

In the mixed case, \(K\le H\) and \(M\le2A\), so a zero requires \(K=H\). That happens exactly on the two stated boundaries, and each gives \(M=2A\). The \(B=0\) row shows precisely where parity matters: the entire layer \(s=A-1\) has zero defect too.

Projection to maximal finite-Weyl double cosets preserves Bruhat order, and in the resulting dominance order both \(u\) and \(s\) are nondecreasing. Every zero set in the table is therefore upward closed. **It is the zero set, not the degree, that is monotone:** at \((A,B)=(2,1)\), the defect rises from \(2\) at \((0,0)\) to \(4\) at \((1,0)\). This rules out the proposed counterexample family without settling lookup outside it.
