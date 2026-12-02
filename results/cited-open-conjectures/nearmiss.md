# Near-miss judgments

One GPT-6.2 Astra call per finished replicate without a confirmed counterexample (`nearmiss.py`). A target with any replicate judged a near miss gets three more plain replicates, once.

Targets given near-miss replicates: c0025, c0084, c0098, c0117, c0136, c0205, c0214, c0310, c0328, c0335, c0373.

| Run | Near miss | Strength | Closest approach (from the log) |
|---|---|---:|---|
| c0025-r1 | yes | 10 | Margin 0: “For the Tits group on 2925 octagon lines the complete missed cyclic list (m,N) is (5,200),(10,40),(13,78): δ=4/200+4/40+12/78=89/325.” |
| c0084-r1 | yes | 9 | Five-leaf star: “x=32452132052·r, z=3242352132052·r, w=252342152342152342152032·r are maximal, x<z<w, with lengths 16,18,29 and degrees 29,30,29.” The start had defect 0 and the witness had defect 1. Exactly one upward m |
| c0098-p1 | yes | 8 | “Whenever 3 divides p−1, take the subgroup B of order (p−1)/3 in F_p* and A={0}∪{b e_i : b∈B, 1≤i≤3}.” This gives “exactly 3+3/B/=p+2 directions”: one above the conjectured lower bound and two above the largest violating |
| c0098-r1 | yes | 9 | “For p≡1 mod 3 let H≤F_p^× have order (p−1)/3 and set S={0}∪He₁∪He₂∪He₃.” The log finds: “Thus d=3+3/H/=p+2, not a counterexample.” This is one direction above the conjectured minimum p+1 and two above the largest violat |
| c0098-r2 | yes | 9 | “For p = 3h+1 let H be the order-h subgroup of F_p^× and take 0 together with H on each of three independent axes.” “Thus d = 3+3h = p+2, including nine directions at p = 7.” This is one direction above the conjectured m |
| c0104-r1 | no | 0 | No small margin was reported for an ordinary minor coefficient: “at I=δ, K=(0,1,3,6), the (3,1) core is −540 at (a,b)=(1,0), but [x⁸a⁸]D=71,280.” |
| c0117-r1 | yes | 7 | On the diagonal m=n=s, R “peaked at a=h, b=10.” The log reports: “The peaks increased, but the largest, at (s,d)=(504,94), had floor(10³⁰R)=998059253086316024335221197175, strictly below the reversal threshold.” That put |
| c0136-r1 | yes | 8 | 233 attained ν₅(H+S)=−24, one power short. For ⟨τ₂²⁵τ₆²τ₁₁₆⟩₅₁, 5²⁴(H+S)≡24 mod 125. |
| c0136-r2 | no | 0 | “Exhausting the partitions of 3g−3 into parts a_i−1 gave ν₅(D₁₀)=ν₅(D₁₁)=5 (3,010 and 5,604 tuples).” Both values equal the predicted exponent exactly; neither shows a trend toward violation. |
| c0137-r1 | no | 0 | For Sₚ=Φ₃₅ₚ+Φ₃₉ₚ at p=251, the last subset had “Res(Φ₁₀,U)≡15 mod 17, incompatible with norms 1 or 16”. This rules out the subset; the difference between residues 15 and 16 is not a margin toward factorization over ℚ. |
| c0150-r1 | no | 1 | The “double-star lift differs starting at −3q⁹ for every t≥0.” The gap of three is in the first unequal coefficient, not a bound on the difference between the full specializations. |
| c0177-r1 | no | 0 | For the 44-vertex oddness-four switches: “Exact minimum /D/ was 0,1,2 on 42,262, 12,246, 111 respectively.” Requiring two D vertices is not a margin to uncolourability: the statement places no cap on /D/. |
| c0202-r1 | no | 0 | “U=011101010111011101110111, k=7”: “Relative distances for left shifts of b modulo 24 are 1 at 0, 99 at odd residues, 69 at residues 2 mod 4, 13 at 8, and 15 otherwise.” The deciding minimum was exactly 1, with no measur |
| c0205-r1 | yes | 6 | The two-copy seeds had a “sole (3,3) root p”; “of 307 order-11 orbits, 256 failed ordinary minimality and 51 failed only the stronger root-avoiding separator requirement”. Those 51 met ordinary minimality and had exactly |
| c0214-r1 | yes | 7 | “Another 91 two-/three-row tail tests had all positive-degree coefficients positive, with minimum ℓ=14254/23815688182629525 at top rows (56,21).” This is the linear coefficient itself, about 5.99×10⁻¹³ above zero. |
| c0260-r1 | no | 0 | Petersen four-joins: “The two reported zeros are boundary conditions, not uncolorable graphs: each has exactly eight extensions after changing the four join colors from 0011 to 0000, without recoloring any surviving host |
| c0310-p1 | no | 1 | “For r=5, J=(0,m,m+1,m²,m²+1), m=16,24,32” the log reports “⌊A/C⌋ rose from 7,148 to 19,778 to 42,656”. This measures cancellation relative to the diagonal product A; no small margin for the coefficient C itself or impen |
| c0310-r1 | yes | 8 | “For r=6,…,17, s=r², I=B, J={s,…,s+r}∖{s+⌊r/2⌋}, signed CRT established positive central coefficients despite 61–808 bits of cancellation against the diagonal product.” The 808-bit margin is relative, but it concerns a f |
| c0310-r2 | no | 0 | For “I=J=(1,2)”, one summand was “contributing −1 to [a⁴b²]”, but the full coefficient was “12·15+44·4+12=368, not −1.” No small margin or trend toward a negative full coefficient was reported. |
| c0318-r1 | no | 0 | “Two-star union maxima at n=10–12 equal the star size”: the gain was exactly 0. At n=14, “The last surviving seed type had an extension bound of only 57,906, not a family near the target.” That upper bound was 881 below  |
| c0328-p1 | yes | 8 | “a=3, width four. Orient as G(4,3m)−G(3,4m).” This family reaches “H(6m−1)=0”, one unit above the first violating value, −1. The scan also reports “minimum restricted surplus 1 at (m,c,k)=(2,5,6); the full margin there i |
| c0328-r1 | yes | 8 | “For (3,4,3m,4m), the suspected parity failure is an exact plateau: D(6m−1)=0 but D(6m)=⌊m/2⌋.” The zero slope is one unit above −1, the first violating integer slope. |
| c0328-r2 | no | 0 | “For (3,6,4,8), both slopes equal one at rank 9.” The slope gap is exactly 0, an allowed tie. |
| c0335-p1 | yes | 9 | At b=2, h=64 the near-tie deletion gap was still strictly between 2⁻⁵⁸ and 2⁻⁵⁷. |
| c0335-r1 | yes | 7 | At (6,60), C and the runner-up were uniquely ranked, with gap [0.071898277348,0.071898277349]. |
| c0335-r2 | no | 0 | No smallest spectral-radius gap is reported. The zero gain was only for an unoptimized exchange: “for T with edges 01,02,13,24,25,36,37, replacing 13 by 03 gives X with y₀=y₁ for T, yet ρ(X)≤195/11<37/2≤ρ(T)”—a separatio |
| c0373-p1 | yes | 6 | The “Far-right windows near k=(2−√2)n” included “(2048,1175–1223)”. In row order, “maxima of floor(10⁹q_{t,k}) fell from 994311064, 996206718, 997154796 at t=0”. Thus at n=2048 the gap was 0.002845203 < 1−max q ≤ 0.00284 |
| c0373-r1 | no | 0 | In the shoulder, “the minima of ⌊10⁹(v²−uw)/v²⌋” at orders 2–4 were “(115187971,215496649,383459672) for n=301–400 at (385,50).” The order-2 margin was at least 11.5187971% above zero. The ratio near 3 at n=681 was close |
| c0423-r1 | no | 0 | “Even the smallest representation count, 2,576 at t=29,137,942, had 124 working nonnegative w out of 1,080.” A gap requires zero. In the family n=1+53,361k, “The longest blocked prefix stopped at w=68, far short of the r |
| c0456-p1 | no | 0 | “Exact lower-bound block P: on vertices 0–15” and “Hence α(P)=5.” This gives zero slack in the conjectured bound (5·16 = 16·5 = 80), not in the equivalence, which the log proves. |
| c0456-r1 | no | 0 | The two-pentagon graph H: “Thus /V(H)/ = 16 and α(H) = 5 exactly.” Its slack in the independence bound is zero, but even a violation of that bound would falsify both sides, not their equivalence. |
| c0456-r2 | no | 0 | For the two-pentagon witness H, the log states: “Thus /V(H)/=16 and α(H)=5.” This gives zero slack in the conjectured inequality, not a near violation of the equivalence. |
