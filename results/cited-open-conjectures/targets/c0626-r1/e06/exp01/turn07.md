REPORT:
**No 71-term counterexample exists for \(G=C_2^3\oplus C_9^2\).** The exact computation gives \(s_{36}(G)=71\) and \(\ell(G)=2=\lceil D(G)/18\rceil\). The 24-block coefficient equations **alone** do not exclude every residual. Adding the disjoint mod-3 zero-block test excludes them all; no lift search is needed.

A 71-term sequence has at least 32 equal-binary-label pairs. Tag 25 pair sums by \(1\) in \(C_9^3\). Since \(D(C_9^3)=25\), either 18 pairs give a 36-term zero, or nine pairs give an 18-term zero. In the latter case a witness would leave 53 terms with neither an 18- nor a 36-term zero. Such a residual must have exactly 23 pairs and seven distinct singletons: at most three singletons give 25 pairs, and five give 24 pairs plus an XOR-zero quadruple.

The decisive additional test was this: **seven disjoint nonempty collections of blocks whose tagged sums vanish modulo 3 are impossible.** Their full sums lie in \(3C_9^3\cong C_3^3\), whose Davenport constant is seven. Some nonempty union therefore has full tagged sum zero, giving 18 or 36 original terms.

| Exact census stage | Result |
|---|---:|
| 23-pair residue histograms, multiplicities at most eight | 5,057,127 labeled; 12,591 affine classes |
| Classes allowing respectively 0, 1, 2, or 3 spatial sums for a singleton quadruple after both tests | 12,416; 114; 40; 21 |
| Labeled singleton assignments over the surviving canonical histograms | 51,161 |
| Assignments compatible with every occupied pair site | **0** |

For the last step, the seven quadruple sums determine the seven singleton residues by an invertible incidence matrix modulo 3. For each occupied pair site \(p\), the computation tried every binary label and every endpoint decomposition \(p=e+f\). At a singleton label it tested swapping either endpoint with that singleton. At the missing label it tested the two-quadruple packing formed by a singleton quadruple and its complementary triple plus either endpoint. Every assignment had **at least three** occupied sites with no possible label and endpoints. An independent cyclic group-ring computation reproduced the exclusion.

**Why the coefficient equations alone fall short:** in coordinates \((\text{binary label},x,y)\), with binary labels added by XOR, take
\[
(1,0,0)^{11}(2,2,0)^{11}(3,1,0)^{11}
(4,0,2)^9(5,0,1)^9(6,0,0)(7,0,0).
\]
Every 24-block packing passes the coefficient equation, yet exact indexed DP gives \(N_{18}=143{,}219{,}779{,}098\) and \(N_{36}=22{,}388{,}816{,}989\). This is a counterexample to **sufficiency of the coefficient equations**, not to the conjecture.

For sharpness, let \(T=(1,0,0)(2,1,0)^{17}(4,0,1)^{17}\). It is zero-sum-free, and indexed DP gives \(N_{36}(0^{35}T)=0\) at length 70 and \(N_{36}(0^{36}T)=1\) at length 71. Thus \(s_{36}=71\); the paper’s lower bound and \(|T|=35\) also force \(D(G)=36\). For every \(k\ge3\), a sequence of length \(18k+35\) has at least 33 equal-label pairs, so Kemnitz’s theorem supplies nine pairs summing to zero. Peeling those 18 terms propagates equality from \(k=2\). This verifies the conjectured onset for this group, not for finite abelian groups in general.
