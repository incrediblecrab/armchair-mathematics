REPORT:
No counterexample occurs in any cyclic word of length \(n\ge3\) over the tested sectors, including arbitrary mixtures and repetitions. The interface computation gives a coloring for every such word, not just for words up to a search cutoff. This rules out the tested necklace family as a route to disproving Conjecture 1.4; it does not settle the conjecture for other near-triangulations.

**Exact local certificate.** Fix the hub and tip colors \((h,L,R)=(0,1,2)\). Every tested sector admits a single assignment satisfying all private vertices such that:
1. \(L\) sees a color outside \(\{0,1\}\).
2. \(R\) either already sees three colors or sees both \(0\) and \(2\).

The enumeration covered **604 flipped disks**: 100 from the octahedral tile, 42 triangulated heptagons, 330 heptagonal disks with one interior vertex, and 132 triangulated octagons. At the fixed tip colors there were five distinct seam-transfer matrices and just two inclusion-minimal ones. With qualities ordered \(\{0\},\{0,1\},\{0,2\},\{0,3\},\mathrm{satisfied}\), their rows as bitmasks were `[13,13,13,13,13]` and `[0,15,15,15,15]`. Both admit the transition \(\{0,1\}\to\{0,2\}\), which is precisely the certificate above. It also survives in all **578 oriented \(G_{14}\) cases** tested: 144 vertex punctures, 8 edge cuts, 98 cuts followed by deletion, and 328 punctures followed by a slit.

**Why every word closes.** Color the hub \(0\), alternate \(1,2\) on the first \(n-1\) tips, and color the last tip \(3\). Adjacent tips differ, so the local certificate applies to each sector by permuting the nonzero colors. At a joined tip of color \(a\), the preceding sector either satisfies it outright or supplies \(\{0,a\}\); the following sector supplies a color outside \(\{0,a\}\). Thus every tip sees three colors, and the hub actually sees \(1,2,3\) on the tips. The double flip does restrict the tips to six ordered color pairs, but it never removes this accepting closure.
