[
  {
    "idea": "1. Test the split three-state hub on a seven-site, entirely rational dictionary.",
    "why": "This is the cheapest of the split-hub proposals: both replacement hub masses are forced, and a parameter choice removes even the quadratic radicals without bounding the rate.",
    "compute": "In the sloping-side family take κ=1/4, a=1/8 and b=7(1−1/ρ)/48. The lower leaf polynomial becomes (1−1/ρ)(u²−9/16), so the lower contacts are L(u) for u∈{−1,−3/4,0,3/4,1}; the upper contacts are Y(−a),Y(b). Start at ρ=2, then vary 1/ρ. Use the prescribed upper masses and test (2.1), normalization and the target moments on all pairs. In raw coordinates the targets are A=C and E[v²]=ρC/2, where C=(ρ−1)/ρ.",
    "progress_signal": "For the contact system Mz=d, z≥0, an exact row Mᵀy≥0, dᵀy=−1 certifies L_S<C: the side-slack bound forces every tie onto these contacts, relays can be eliminated, and the finite LP attains its optimum. A feasible z proves equality at that rate. On this slice the basis-sign tests are univariate and rational."
  },
  {
    "idea": "2. Force one missing upper leaf to split into two prescribed loads at ρ=15/7.",
    "why": "Unlike a hub-only split, this removes both a hub and a leaf. The two upper endpoints vary independently, yet there are only eight usable contacts and the search can be kept rational.",
    "compute": "Use D(x)=(x,(5x−2)/7), U(y)=(y,y+6) and P=conv{D(−2),D(1),U(l),U(r)}. Parameterize each moving lower root by x instead of y: y=(40x²+278x)/(26x−30). Start with x=1/4,1/6, giving l=−144/47, r=−61/33. Test the six lower abscissae {−2,0,2/5,3/4,1/4,1/6} and the two upper endpoints. Fix their upper masses to (r+5/2)/[(r−l)(l+22)] and (−5/2−l)/[(r−l)(r+22)], respectively.",
    "progress_signal": "Exact infeasibility at A=B=1 certifies a gap against the planted design D(−1),D(3/4),U(−5/2). Feasibility proves equality for that endpoint pair; varying the two rational root parameters gives further rational LPs."
  },
  {
    "idea": "3. Test the ρ=3 four-state path immediately after an upper dictionary root leaves the polygon.",
    "why": "Both lower hubs disappear, only two lower contacts remain, and their masses are fixed. The root-exit boundary identifies a specific test rather than a blind parameter sweep.",
    "compute": "Take k=3, θ=2 in the family h(u)=(u+9)/6, l(u)=(u−7)/2. The lower abscissae are 2/3 and 17/3; the upper ones are −11/3, 0, 28/3 and (3±3√17)/4. On the lower rail, t=15−u satisfies Σpt=9/2 and Σpt²=774/13, fixing both masses. Test all pairs on these seven sites over Q(√17), with raw targets A=207/13 and E[w²]=51/13.",
    "progress_signal": "A Farkas row gives a counterexample after vertical scaling by √(69/17). If feasible, compare the two cells bordering θ=(33+2/k)/27; disappearance of the root alone is not evidence of a gap."
  },
  {
    "idea": "4. Decide the entire large-extension tail of the fixed-rate spectral-completion family with one LP.",
    "why": "The ρ=47/15 construction has an advantage over the other spectral proposals: sufficiently remote vertices stop contributing usable sites or leaf roots. No eigenvalue computation or asymptotic LP is needed.",
    "compute": "Use h(u)=437/430+117u/215 and l(u)=−11/10+13u/60 with the proposed right-end extensions t and 3t. Start at t=2000. Semigroup confinement gives l(u/2)≤h(u)/8 and hence u<31 for occupied u≥0; on the lower rail also impose (13/60)u−ρl(u)≥0. Check the moving-vertex leaf polynomials on those retained intervals: their t-coefficients have magnitude greater than 1 and their fixed terms have magnitude below 2000. Maximize A on the resulting fixed contacts.",
    "progress_signal": "An exact dual bound max A<1 certifies t=2000 as a counterexample. If max A≥1, mixing with the vertical-axis contact pair proves equality for every t≥2000, retiring the whole tail."
  },
  {
    "idea": "5. Compare an entire ladder moment interval with the dictionary interval using only two extremal walks.",
    "why": "This merges the skew and staggered ladder proposals. It tests redistribution for every column count and every balancing scale at fixed rail parameters, rather than testing one missing column at a time.",
    "compute": "Start with the skew rails X₊(t)=(1+2t/3,−1+t/3), X₋(t)=(−1+t/3,1+2t/3), ρ=3 and t∈[−2,5/2]. The extremal column pairs {−2,9/4} and {−9/5,5/2} give the raw ladder A-interval [19/6,389/120]. Compute the minimum and maximum A on the full dictionary contacts of both rails. Use the staggered family with its two extremal column laws as the asymmetric variant.",
    "progress_signal": "A certified endpoint a outside the dictionary interval gives a counterexample with vertical scale squared a/(9/2−a). Containment of both endpoints rules out every matched-scale skew ladder at these parameters by convexity."
  },
  {
    "idea": "6. Test a single bridge whose two interior terminals cannot be replaced by the four vertices alone.",
    "why": "The vertex obstruction is already exact. The remaining question is narrowly defined: do the additional axis, tangency and leaf contacts repair it? This is a cheaper representative than the short-resistor spectral paths.",
    "compute": "Take r=4, a=5/4, b=−6 in the single-bridge family, with L(v)=((v−3)/4,v) and R(v)=((v+6)/2,v). On L(−1),L(1),R(−2),R(2) the normalized path masses are (34,52,16,7)/109, giving raw A₀=223/109 and B₀=178/109. Generate both contact lists using all four actual polygon vertices and maximize raw B with unrestricted cables.",
    "progress_signal": "A dual upper bound below 178/109 certifies a gap at vertical scale squared 223/178. Otherwise mix with L(0),R(0) to reach B₀. Only if the small instance ties is it worth continuing along a=1+1/r, b=−2(r−1)."
  },
  {
    "idea": "7. Displace a degree-three hub while keeping all three of its leaves as vertices.",
    "why": "The tilted trapezoid tests a genuinely different redistribution problem from the two-leaf split: one missing mass must transmit three noncollinear cable forces. It still has a one-parameter rational witness.",
    "compute": "Start at k=3, ρ=6. The hub is h=(2/5,12/5), its leaves are (6/5,−4/5), (−12/5,−2/5), (4/5,−6/5), and the polygon replaces h by (16/45,116/45). Each planted mass is 1/4 and the three hub conductances in leaf order are 3/8, 3/14, 1/2. Generate the dictionary on the two equality sides and test A=B=2 on all pairs, not just stars.",
    "progress_signal": "Contact infeasibility certifies L_S<2 against the planted star and the bound A+B≤4. If feasible, use exact root and basis signs in 1/k to test the large-rate tail."
  },
  {
    "idea": "8. Test unequal parallel rails with forced 5:1 mass, rather than repeating the symmetric strip experiment.",
    "why": "The logged strip equality does not cover this geometry: the lower rail misses u=0, the rail masses cannot be chosen freely, and every planted path edge crosses the strip.",
    "compute": "Use H(u)=(u,ku+b), D(u)=(u,ku−5b), k=(n²−3)/(4n), b=(n²+1)/(4n), ρ=(n²+3)/2, with the proposed asymmetric extensions. Fix e=1/12 and start at n=3. Impose upper and lower masses 5/6 and 1/6, respectively, and test the contact system at A=B=5(n²+1)/(n²+9). For a parameter sweep, sorted cross-rail budget matching and adjacent same-rail cables give exact prefix tests.",
    "progress_signal": "At n=3 the target is 25/9. A Farkas row for the unrestricted contact system certifies a gap; a feasible solution proves equality for that asymmetric strip, not for all n."
  },
  {
    "idea": "9. Use one rational rapidly mixing-pairs path as the representative unbounded-rate zigzag.",
    "why": "Several rate-dependent four-state paths test the same mechanism. The fixed-mass e,f construction keeps all three planted edges crossing between nonparallel rails without introducing an algebraic eigenvalue or a balancing scale.",
    "compute": "Take z=1/m, e=(−1,−1,1,1), f=(−1,3,−5,1)/2, xᵢ=(eᵢ+zfᵢ,fᵢ−zeᵢ) and ρ=(2+z)/[z(1−2z)]. Fix both extension parameters to 1 on rails [2,4] and [1,3]. Start at m=4 and maximize A on the dictionary contacts. For the unbounded tail, isolate root-membership and LP-basis signs in the single variable z.",
    "progress_signal": "An exact contact dual below 1+z² certifies a counterexample at the specified integer m. A maximum at least 1+z² proves equality there by mixing with the vertical-axis pair. A tail sign counts only after its validity interval is isolated."
  },
  {
    "idea": "10. Change the vertex-hub list by clipping a corner while leaving both optimal contact lines fixed.",
    "why": "The five-neighbor Voronoi proposal adds a feature absent from the quadrilateral variants: a flip changes which vertices generate leaf roots. The design graph itself must remain unrestricted.",
    "compute": "Start at R=3, tested rate ρ=2. In raw coordinates put U=(v−u)/2, D=(2u−v)/4, T=v−u/3 and F=−v. Use U,D≤1, T,F≤1+t and U+T≤9/4; compare t=1/8 and t=1/2 on opposite sides of the flip. The planted raw moments are A₀=7/2, B₀=1. Regenerate roots on U=1 and D=1 from every actual vertex after each clip, then maximize raw B.",
    "progress_signal": "A certified maximum below 1 gives a counterexample after vertical scaling by √(7/2). Otherwise the horizontal-axis pair permits mixing to B=1. Comparing the exact contact lists distinguishes an actual change in attainable moments from a merely combinatorial flip."
  }
]
