REPORT:

**No counterexample found.** Changing the signing can double the radius at fixed Randić index, but no tested signing, rung set, or asymmetric private-leaf layer produced \(R<\mathrm{rad}\).

The exhaustive chorded-cycle search covered **159,295 connected lifts**: two chords on \(C_5,\ldots,C_{14}\), or three on \(C_5,\ldots,C_{10}\), with zero or one rung. In 159,285 cases, \(R\ge\mathrm{rad}+1\), so a private-leaf layer could not reverse the inequality. In the remaining ten, the cost of even one leaf sufficed.

The closest recorded case is reproducible: take \(C_5\) in cyclic order \(0,1,2,3,4\), add chords \(02,13\), cross only edge \(40\) between sheets, and add no rung. All ten vertices have BFS eccentricity \(4\). Four edges have degree product \(6\) and ten have product \(9\), giving
\[
R-\mathrm{rad}=\frac4{\sqrt6}+\frac{10}{3}-4
=\frac{2\sqrt6-2}{3}>0.
\]
On \(C_{13}\) with the same chords, crossing only the closing edge gives radius \(12\); crossing only the two chords gives radius \(6\). Both have exactly \(R=8+4/\sqrt6+10/3\).

For any **nonempty rung set** \(S\), the maximum bare radius over all signings is exactly
\[
1+\min_v\max_w\min_{s\in S}\bigl(d(v,s)+d(s,w)\bigr),
\]
with distances in the base. A route through \(s\) reaches either target sheet by taking or skipping its rung; the all-zero signing attains the bound because every opposite-sheet route must use a rung. Separately, on 16 stretched chord and page cores of base ranks 14–36, the certified gap exceeded \(7\) for every connected signing with up to two rungs, even allowing private leaves.

**The sparse-rung direction looks unpromising.** For minimum-degree-two bases, the exact bounds exclude every base rank from 2 through 14 without leaves, and 2 through 10 with arbitrary private-leaf supports. Independently of rank or subdivision lengths, they also exclude bare lift maximum degrees \(3\) through \(9\), even after adding those leaves. With at most two rungs, a surviving branched base must have bare lift maximum degree at least \(10\) **and** cycle rank at least \(10\) in the subgraph of direct edges between base vertices of degree at least three. These are exclusions, not a proof of the general statement.
