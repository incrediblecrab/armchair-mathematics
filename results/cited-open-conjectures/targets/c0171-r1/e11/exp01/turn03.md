REPORT:

**The degree-8 hypothesis holds** for a globally minimal counterexample of the stated one-block form. No counterexample to \(R\ge\mathrm{rad}\) was found. The deletion argument establishes this reduction, not the full conjecture.

The exact graph audit covered 31,906 block/arm profiles of radius at least 3, using atlas blocks through order 6 and selected \(K_{2,d}\) and fan profiles for \(d=5,6,7\). None of 61,237 boundary deletions lowered the radius. All 57,196 deletions eligible under either degree test strictly lowered \(R\), including all 54 eligible degree-7 deletions. There were 66 even-path remnants.

**Why the radius cannot fall.** Every center lies in the block: an arm root has eccentricity at least 3, so a farthest vertex lies outside its own arm of length at most 2. Moving out along that arm strictly increases the distance to that vertex. Now delete an unarmed boundary vertex \(v\); the graph stays connected. If the radius fell, a new center \(c\) would see every survivor within \(r-1\) in the original graph and \(v\) within \(r\) via a surviving neighbor. Thus \(c\) would be an old center with \(v\) uniquely farthest. But for an armed root \(b\) adjacent to \(v\), its tip satisfies
\[
\mathrm{dist}(c,\mathrm{tip}_b)\ge \mathrm{dist}(c,b)+1\ge \mathrm{dist}(c,v).
\]

**Exact deletion certificate.** At a neighbor \(x\) of \(v\), put \(q=d_x-1\), \(u=\sqrt{1+1/q}-1\), and \(a_x=1/\sqrt{d_x}\). Splitting the cross term equally, the recovered weight at \(x\), divided by \(a_x\), is at most \(qu=1/(2+u)<1/2\): every effective neighbor weight is at most 1. This is strictly less than or equal to the removed-edge factor \(1/\sqrt{d_v}\) when \(d_v\le4\), with strict net decrease. Subject to the even-path check below, minimality therefore excludes all such boundary vertices.

Now assign the whole cross term to the old degree-2 endpoint when there is one, splitting it otherwise. At an **unarmed** neighbor \(x\), every effective weight is at most \(1/\sqrt2\): a changed neighbor of old degree at least 3 has new degree at least 2, and a changed degree-2 neighbor takes the cross term itself. The only ambiguity would be two adjacent degree-2 neighbors of \(v\). They form a component of the connected block minus \(v\), forcing the block to be their triangle with \(v\). All three are unarmed, so this is \(C_3\), of radius 1. Thus unarmed recovery divided by \(a_x\) is strictly below \(1/(2\sqrt2)\).

At an **armed** neighbor \(x\), every other block neighbor has old degree at least 3: a degree-2 one would itself be an excluded unarmed boundary vertex. Its effective weight is therefore at most \((1/\sqrt3+1/\sqrt2)/2<13/20\); the one arm neighbor contributes at most 1. Normalized recovery is bounded by
\[
u\,\frac{13q+7}{20}<\frac38,\qquad q\ge2.
\]
Squaring the positive sides of the equivalent square-root comparison gives numerator \(104t^2+333t+54>0\), where \(t=q-2\). Since \(1/(2\sqrt2)<3/8<1/\sqrt7\), every neighbor recovers strictly less than its removed edge for \(d_v\le7\).

**Even-path remnant.** If \(G-v\) is an even path, write \(d=d_v\), \(f(i,j)=(1/\sqrt i-1/\sqrt j)^2\), and \(Q=n-2R=\sum_{xy\in E}f(d_x,d_y)\). Counting the two path ends, at most \(2d\) internal degree mismatches, and the \(d\) restored edges gives
\[
Q\le 2f(1,3)+2d f(2,3)+d\max_{j=2,3} f(d,j).
\]
For \(d=2,\ldots,7\), integer-square-root enclosures give respective upper bounds \((459,509,664,864,1096,1352)/1000\). Each is below \(\max(1,d-2)\le n-2r\): \(n\) is odd, and a spanning tree extending the \(d\)-star has at least \(d\) leaves, at most two on its diameter. Hence **the original graph has \(R>r\)** even when the remnant is exceptional. For example, attach a length-2 arm at each of two vertices of a triangle and delete the third. Both radii are 3, but \(R(G)=\sqrt2+4/\sqrt6+1/3>3\), whereas \(R(P_6)=\sqrt2+3/2<3\).

Thus a boundary vertex of degree at most 7 either yields a smaller nonexceptional counterexample or has an even-path remnant that certifies the original was not a counterexample. Both contradict minimality.
