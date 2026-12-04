No counterexample. Equality is established for 6≤N≤52; Q(53)=Q(54)=12 is reported. The evidence favors equality at 55–57, but those lengths remain open in this investigation. The latest report excludes masks at all heights; neither its explicit mask nor its local progression is a winning integer progression.

Exact win test. Reverse to q>0. The m-th positive benchmark root is b_m=3m−2 for odd m, 3m−1 for even m; its first length is B(m)=1+(b_m²−1)/24. A block of m roots of r²≡a mod q from x to y wins at length N iff 1+(y²−x²)/q≤N<B(m). If zero occurs, square offsets from it are s·j² for s the squarefree part of q, so m hits need at least 1+(m−1)²≥B(m) terms. The benchmark indices through length 57 are {0,1,2,5,7,12,15,22,26,35,40,51}; B(12)=52 and B(13)=58. Excluding every 13-hit mask in [0,56] settles 55–57 together.

New obstruction. For a sextuple S inside a hit mask H, x=a/q gives a point on y²=∏_{i∈S}(x+i). If x is p-integral, one translate of H modulo p must lie in zero plus one quadratic character class: nonzero hit residues have square ratios. H can fail this test even when S passes. This forces the point into an infinity disk. A rank-one Jacobian annihilator (u+x)dx/y has unit constant coefficient in t=1/x at both infinities; its integral has only the known infinity as a zero in each disk.

Explicit exclusion: S={0,1,12,22,51,53}, H={0,1,2,5,7,12,16,22,26,35,51,53,56}. At 19 the sole surviving test for S requires i+4 square or zero. Indeed 308+i gives five square units and 19² locally, but 56+4≡3 is a nonsquare. With L=713592, X=L/x, Y=L²y/x³, the odd-model roots are (−713592,−59466,−32436,−13992,−13464). Reported descent ranks at ∞,2,3,5,7,11,13,17,29,31,41,53 are cumulatively 2,8,12,16,20,24,28,32,36,40,43,43 on 48 columns; rational 2-torsion has dimension four. For D=[(0,L²)−∞], Mumford pairs for 4D,62D modulo 6859 are ((1796,42,1),(422,5820)), ((5653,5742,1),(384,6827)), ascending coefficients. Reported traced integrals of dX/Y,X dX/Y are (I,J)=(2242,3933) mod 6859, giving u=−LI/J=18 mod 361. First-order check: modulo U=X²+4X+10 over F₁₉, the root displacement divided by 19Y is −(15X+13)/[(2X+4)(4+6X)]=1+9X; its trace and that of X times it are 4,17, agreeing with (I,J)/19 mod 19.

New coverage: start with 948,465 thirteen-index masks sharing ≥10 benchmark hits. Remove four-term APs, violations of short subprogression bounds through 51, and all 124 old sextuple placements. Of 64,509 remaining, 39 sextuple–prime certificates reportedly exclude 28,918 distinct masks, leaving 35,591. SHA-256 of sorted little-endian uint64 masks: pool 455d66388d200bcc81f549f16c75c5e2bb8bcd3ec69e9db5a54ed915176f6c7a; excluded c4ff36dfc3d9da7efcff1ec9b2324023278e60427c3a77e61dd8b9b552712b44. Row key: S without 0 / descent columns (constraints=columns−5) / p:u mod p² / marginal exclusions including translations and reflections:
2,13,18,31,53 /44/ 19:148,23:198 /9815
2,13,18,41,53 /44/ 19:79,29:230,31:946 /2454
2,13,27,41,53 /40/ 19:120,29:725,31:621 /2021
2,13,31,41,53 /48/ 19:50,23:482 /208
2,13,18,48,53 /40/ 19:282,29:489,31:568 /421
1,12,22,51,53 /48/ 19:18,23:141 /1506
1,22,35,40,53 /40/ 19:265,23:420,29:786 /358
2,13,18,31,52 /40/ 19:321,23:402 /511
2,13,31,46,53 /48/ 19:174 /382
2,27,38,41,53 /44/ 23:419,29:98,31:211 /594
1,12,15,51,53 /44/ 23:122,29:62,31:696 /16
1,12,17,30,51 /36/ 19:204,23:197,31:424 /7083
2,18,27,31,51 /40/ 19:228 /346
5,22,35,40,53 /40/ 19:173,23:66,29:799 /52
2,27,31,48,53 /48/ 19:339 /0
1,12,37,40,52 /36/ 19:351,23:305,29:582,31:410 /3151
Rows 6,13,14,15,16 pass the sextuple-only translate test at every odd prime with distinct indices (direct check through 1300; above, genus-17 Hasse–Weil bound exceeds 32 points at infinity). Together they exclude 21,097 masks, 3,791 containing none of the other eleven shapes; 500 of the latter survive full-span and reported length-52/54 restrictions.

Earlier 7-adic sextuples force infinity without H: six distinct residues leave ≥5 units in a character class of size only three. Row key: S without 0 / columns (constraints=columns−5) / annihilator (u,v) mod 343 / marginal masks:
1,2,31,53,55 /40/ (25,242) /8176; 1,11,12,23,24 /28/ (103,318) /3616; 2,24,26,53,55 /40/ (257,232) /3398; 3,22,25,51,54 /36/ (169,113) /2508; 1,3,13,53,54 /32/ (58,320) /2372; 1,23,41,52,54 /48/ (333,88) /2268; 1,2,12,53,55 /40/ (233,111) /1984; 1,11,30,41,52 /40/ (28,34) /1944. First-row descent ranks 2,8,12,16,20,24,28,32,35,35; traced integrals (707,175) mod 2401. The 124 placements removed 26,266 of 94,382 reconstructed masks, leaving 68,116. By construction those exclusions are disjoint from the new 28,918: 55,184 distinct across pools, not 55,184 historical survivors. Historical overlap remains unknown; the former lower bound 3,989 depends on unestablished filter provenance.

Historical sieve: 13 hits force five in a 19-term block. Of 1,473 normalized five-hit classes, 476+11+10+1=498 were reportedly excluded. The last, {0,3,4,10,13}, removed 2,414 of 49,226 masks, leaving 46,812. Its five elliptic factors reportedly have rank one; at 11 the height difference is 9 on t=(121u²−1)/10 and 7u+10u² on t=11u, where a further condition 3u²=0 eliminates the other residue u=7. Audit descent, height corrections and disk reductions. A reduced-height search through 2²⁵⁶ gave 159 ties across 7,410 placements, only (1+24j,24), −5≤j≤1 up to reversal and square scaling; no wins. The implied height lower bound depends on exhaustiveness.

Dependencies and dead ends. At 53 the forced indices 0,1,51,52 led to 360 choices covered by 114 pair exclusions. At 54, reported length-52 rigidity (718 certificates over 56,928 reflection classes) forced 0,1,52,53; 234 pair exclusions covered 3,378 choices. Recover these or the alternative 45,334-clause unsatisfiability certificate. At 55 a winner conditionally needs 0,54 and d∈{1,2}, e∈{52,53}. Pair (2,52) requires X>27 on Y²=X(X−1)(X+675), outside the reported complete finite X-list {−675,−25,0,1,27}. Scanning reduced (r_d−r₀)/(r₅₄−r₀) through denominator 8192 gave at best six hits (4761+280i). Constant Mordell–Weil sieve representatives do not exclude nonconstant lifts; impose additional mandatory hits. The start 1 with step 120 never improves B(m); tested consecutive-prime CRT splits and primorial steps produced no win.

Priority: regenerate the historical masks, reproduce both new digests, and measure intersections directly. Apply the full-mask translate test to survivors including masks with fewer than ten benchmark hits; rank sextuple–prime pairs by distinct survivors removed. Independently reproduce local descent images and integral pairs before promoting the reported exclusions to proofs.