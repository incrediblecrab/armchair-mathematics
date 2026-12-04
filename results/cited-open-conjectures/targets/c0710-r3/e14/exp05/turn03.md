REPORT: No counterexample at \(N=57\) in the missing-pattern branch. The exact maximum in this branch is **12**. Thus any 13-hit primitive progression must exhibit all seven nonconstant sign patterns, up to simultaneous reversal, on **every** four-hit block of span at most 14. Thirteen hits guarantee at least one such block: the 12 successive gaps split into four groups of three, and their total is at most 56.

I exhausted all 364 blocks \((0,i,j,D)\) with \(D\le14\) and every integer \(1\le K\le16D^2\): **773,136 block–\(K\) pairs**. The norm calculation gave 489 positive rational block–\(z\) pairs; exact square tests retained 483. An independent inversion recovered the same 483: for each signed cycle product \(P=\pm K/4\), set
\[
L=i(i-j)(D-j)D,\qquad U=P+L/P-2iD+j(i+D).
\]
For four actual hits, \(U\) is a positive rational square, and \(S=(r_0+r_j)^2\), with signed roots, satisfies
\[
((D-i)^2-U)S^2-2(i+D-j)US+U(U-j^2)=0,\qquad
z=\frac{(S-j)^2}{4S}.
\]
For each recovered \(z=h/l\), I counted squares in \(h^2+n h l\) at every eligible window placement. Of **21,851** verified-seed placements, none reached 13. Only 26 block–\(z\) pairs reached 12, all in normalized windows with \(q=24\) and \(a=1+24s\), \(-5\le s\le1\).

The control recovered \(z=1/24\) on \((0,1,2,5)\) at \(K=15\): the signed roots \((1,5,-7,-11)\) give \(4|6(-2)(-18)(-10)|/24^2=15\). The benchmark’s exact hit indices are \(0,1,2,5,7,12,15,22,26,35,40,51\). The missing-pattern route is therefore exhausted as a source of a strict win; the all-pattern branch remains open, so this does **not** establish \(Q(57)=12\).
