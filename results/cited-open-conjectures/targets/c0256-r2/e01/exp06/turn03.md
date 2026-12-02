REPORT:
**No counterexample. The proposed family is ruled out for every power of two in the specified odd-count window.** Whenever a candidate exceeds \(5N/8\), its pair core already contains a cube with three equal generators. Adding singletons cannot remove it.

At \(N=128\), all **1,632** parameter pairs \((u,P)\) passing the spacing, size, and odd-count filters had such a cube. For example, take \(u=43\), \(uP=[43,84]\), and \(S=\varnothing\). This gives \(|A|=84>80\), but the generators \((43,43,43)\) have seven sums \((43,43,43,86,86,86,1)\bmod128\), all in \(A\).

**Uniform certificate.** Write \(Q=uP\subseteq M=[a,N-a]\), where \(a=\lfloor N/3\rfloor+1\) and \(m=|M|\). The even count is \(|P|\), so exceeding \(5N/8\) with fewer than \(N/3\) odd elements requires \(|Q|\ge k=\lfloor7N/24\rfloor+1\). Thus \(M\) has at most \(h=m-k\) holes. Reflect the coordinate if necessary so \(a\le u\le N/2\); this uses \(1\in P\).

Spacing forbids two points of \(Q\) at distance \(d=N-2u\). Each of the \(m-d\) pairs in \(M\) at this distance must meet a hole. Each hole meets at most two pairs, so \(d\ge m-2h\ge m/2\), where the last inequality follows from \(3m\le N+1\le4k\) for \(N\ge64\). The pairs are therefore disjoint, giving \(d\ge m-h=k\) and \(u\le U=\lfloor(N-k)/2\rfloor\).

Set \(T=\lfloor(N-U-a)/3\rfloor\). For each positive \(t=fs\le T\) with \(f\in\{1,6,8\}\) and \(\gcd(s,6)=1\), pack the triple
\[
\{N-u-t,\ N-u-2t,\ N-u-3t\}\subseteq M.
\]
These triples are disjoint: the nine products \(jf\), \(j\in\{1,2,3\}\), are distinct and have no prime factors other than \(2,3\). **If one triple misses all holes, then \(-t,-2t,-3t\in Q+u\subseteq uA\)**, exactly the cube \(B_3(-t,-t,-t)\) in dilated coordinates.

For \(N=64,128,256,512\), the exact **(packed triples, maximum holes)** counts were respectively **\((3,2),(7,5),(11,10),(23,21)\)**. Smaller powers have no integer odd count in the window. For \(N\ge1024\), the number of positive integers coprime to \(6\) up to \(x\) is at least \(x/3-2/3\), so the packing has at least \(31T/72-2\) triples. Using \(T\ge5N/48-4/3\) and \(h\le N/24+1/3\), its surplus over the hole count is at least
\[
\frac{11N}{3456}-\frac{157}{54}>0.
\]

Thus even allowing **arbitrary** subsets of the middle interval, rather than one interval per mod-8 class, cannot rescue this construction. The general conjecture is not settled by this obstruction.
