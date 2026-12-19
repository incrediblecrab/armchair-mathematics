REPORT:

**No counterexample: the exact maximum for this entire satellite construction is \(2^{h+s}\), even when \(L>2/3\).** Thus its maximum density is \(2^{h+s-n}=2^{-|B|}\). This rules out the proposed construction, not counterexamples for arbitrary \(B\).

**Exact certificate.** Write \(x=(s+1)i+r\), \(0\le r\le s\), and assign it the binary column \((e_i,f_r)\), where the \(e_i\) form a basis of \(\mathbb F_2^h\), \(f_0=0\), and \(f_1,\ldots,f_s\) form a basis of \(\mathbb F_2^s\). Every translated block had rank \(h+s\) in all 12 computed cases. This holds for every parameter: if the block’s full coset is \(r\), its columns include every \((e_i,f_r)\). Adding the matching such column to each satellite leaves the \(s\) vectors \((0,f_j+f_r)\), \(j\ne r\), which are independent. Distinct compatible holes lie in a common block, so their column XORs differ. There are only \(2^{h+s}\) XORs, and all subsets of \(D\) attain the bound.

The exact overlap count for \(h\ge2\) gives
\[
L=\frac{(h-1)(2^h-1)+3sh+8(2^s-1-s)}{2^{h+s}}\longrightarrow\alpha.
\]
At \(s=4\), increasing \(h\) from \(8\) to \(16\) moves \(L\) from \(1969/4096<2/3\) to \(983305/1048576>2/3\), without changing optimality of the principal family.

**The nonprincipal maximum \(M\) is asymptotic to \(2^h\).** For the lower bound, take all subsets of \(H\) and **all \(sh\) exterior singletons**. Any two singletons in distinct cosets have a witness: use the full coset of the first and shift its satellite onto the second. Every exterior singleton is likewise compatible with \(H\), but no block covers the whole family.

For the upper bound, a hole with two points in one coset forces that coset to be full in every witness. Nonprincipality requires two witnesses, whose intersection is exactly that coset; compatibility therefore confines all such holes to one coset. Every remaining hole of size at least two needs witnesses with *different* full cosets. Writing \(c_u=|D\cap(D+u)|\), counting their intersections gives
\[
2^h+sh\le M\le 2^h+sh+\frac n2\sum_{u\notin H}(2^{c_u}-1-c_u).
\]
At \((s,h,n)=(4,16,80)\), the outside overlaps \(2,3,4,5\) have multiplicities \(58,2,2,2\), giving **\(65{,}600\le M\le71{,}200\)** against the benchmark **\(1{,}048{,}576\)**. For fixed \(\alpha>0\), the additive upper error is \(O_\alpha(s^2 4^s)=o(2^h)\), so the nonprincipal ratio is \((1+o(1))2^{-s}\).
