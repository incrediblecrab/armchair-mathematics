[
  {
    "idea": "Enumerate all equal-root-sum quartets at N=70; use the same calculation to discard them at N=57.",
    "why": "Three index offsets determine the progression up to square scaling. This is a cheap, cutoff-free search at 70, not restricted to the previously tested Gaussian family.",
    "compute": "Anchor the quartet at 0<i<j<k≤69, with outer and inner roots having common sum T. Then T²/q=[k²−(j−i)²]/[2(k−i−j)]=U/V in lowest terms. Keep k>i+j and U>kV. Set q'=4UV and a'=(U−kV)². Count squares by integer square root in every (70,q',a'+s q') with k−69≤s≤0. At N=57, k≤56 gives U≤3135 and V≤112, so q'<10⁹ and the reported sweep already excludes this branch.",
    "progress_signal": "Fourteen hits at 70 beat the benchmark's 13. Exhaustion without one excludes every equal-root-sum quartet at 70, regardless of original step size. The current evidence favors equality; no counterexample is supplied."
  },
  {
    "idea": "At N=57, extend the cutoff-free divisor search to 16 root residues by matching pairs up to sign.",
    "why": "For q=DH with D≥H, D>2 and R(D)≤16, thirteen primitive roots occupy at most eight classes modulo sign, forcing two disjoint pairs. If the root diameter is below D/2, both pairs have the same root sum, already excluded. Otherwise the least root is below 56q/D and the largest below √(3192q), so every paired sum or difference divisible by D is kD with k≤112.",
    "compute": "Translate the smaller endpoints to indices 0 and t>0. Enumerate disjoint pairs (0,n),(t,t+n') in [0,56] and 1≤k,k'≤112. Solve (k'r−n'/k')²−(kr−n/k)²=4rt for rational r=D/H≥1. Write z=(kr−n/k)²/(4r)=U/V>0 in lowest terms. Count squares in U²+jUV in every 57-term window containing the four endpoints. The same loop covers the proposed 1/2≤r<1 extension when R(D)≤8: use pairs agreeing without sign, for which k²r<n forces k≤10.",
    "progress_signal": "A 13-hit window is a certificate against 12. An exhaustive miss for r≥1 covers all remaining R(q)=128 and 256 steps: their prime-power factors can be partitioned into two products each having R≤16. No separate scan of narrower two-factor-reconstruction families is needed."
  },
  {
    "idea": "Use one exact S-unit enumeration to search all exponents on S={2,3,5,7,11,13} at both N=57 and N=70.",
    "why": "Pairing twelve successive hit gaps forces a triple of index span K≤9 at 57 or K≤11 at 70. For roots x,x+du,x+dw with gcd(u,w)=1, the three root gaps divide iq, (K−i)q and Kq respectively. Thus u, w−u and w are S-smooth at both lengths. The 70-term search is not subsumed by the 57-term divisor restriction.",
    "compute": "Enumerate the certified positive S-unit solutions u/w+(w−u)/w=1. For each allowed 0<i<K compute z=(iw²−Ku²)/(2(Ku−iw)) and b=u(2z+u)/i; skip zero denominator or nonpositive z,b. These are x/d and q/d². Count rational squares in z²+jb for all length-N windows containing [0,K], testing reduced numerators and denominators. Clear denominators by a common square for any win.",
    "progress_signal": "One list tests infinitely many steps at two lengths. The targets are 13 and 14 hits respectively; only a certified complete S-unit list supports a prime-support exclusion."
  },
  {
    "idea": "Merge the fixed-step CRT and lattice scans into a shorter divisor-pair sweep.",
    "why": "For fixed q, a winning window must contain a successive hit gap h≤4 at 57 or h≤5 at 70. Factoring hq enumerates every possible endpoint pair directly, without enumerating sign assignments, lattice points or square classes.",
    "compute": "At 57 test products of nine distinct primes in [31,79]; at 70 test products of seven distinct primes in [31,73]. For each h and each same-parity factorization hq=δσ with 0<δ<σ, set x=(σ−δ)/2 and count squares in x²+jq for every length-N window containing indices 0,h. For the proposed eight-prime P^e at 57 only e=1,2 need this scan: for e≥3 the product D of the four largest powered factors satisfies D²>56q. All 13 residues modulo D are then distinct, at least five opposite pairs occur, and their sums occupy at most two multiples of D, forcing an excluded equal-root-sum quartet.",
    "progress_signal": "Record an exact winning window or an exhaustive miss per step. Omit the seven-odd-prime-power scans at 57 altogether: 7·42<4·78 forces a pair disagreeing on at most three signs. Write its difference and sum as kD,lH, where D,H are the coprime agreement and disagreement products and h=kl≤56. A disjoint pair agrees modulo H; write its difference as uH and its index gap as n. Positivity gives D<56H and (ku)²<hn≤3136. Comparing the smaller endpoint squares modulo H after clearing 4u² gives H dividing n²−(ku)². If n=ku instead, (u²−l²)H=(4t+2n−2h)D for the nonzero endpoint displacement t, with nonzero right side. Hence H≤3135 in either case and q<56·3135²<10⁹, already swept."
  },
  {
    "idea": "Reconstruct the Gaussian four-pair family directly from its index differences, first at 57 and then at 77.",
    "why": "The three surviving difference sets at 57 make the first pass particularly cheap. In the independent-conjugation family, two pairs of circle points have the same mean angle modulo π, so their signed real parts determine the radius. No Gaussian-factor height cutoff is needed.",
    "compute": "At 57 use only (8,26,28,30), (14,38,40,52), (19,33,37,39); at 77 use distinct positive same-parity differences ≤76. For every signing u_i=±d_i and pairing, solve A(u_i+u_j)²+B(u_i−u_j)²=1 for both pairs. Require positive A,B and a rational radius U>max d_i with U²=(1/A+1/B)/4. Put s=max d_i and reduce (U−s)/2=H/K. Test H²+nHK at all eight indices (s±d_i)/2, then in every length-N window containing [0,s].",
    "progress_signal": "Require 13 hits at 57 or 15 at 77. A miss excludes only the common-mean-angle family; it does not eliminate any exceptional octet as an unrestricted index pattern."
  },
  {
    "idea": "Solve surviving five-in-19 blocks by their two elliptic quotients, starting with {0,1,3,7,8}.",
    "why": "Every 13-hit window at 57 contains such a short block. This targets a necessary condition without repeating the denominator or root-width scans. First discard masks containing known forbidden affine subpatterns; reserve expensive point computations for blocks still needed by surviving masks.",
    "compute": "For a block {0,d,i,j,k}, put u=x_d/x_0, t=(u²−1)/d and f(X)=∏_{v∈{i,j,k}}(1+v(X−1)/d). Use Y²=f(X) and V²=Xf(X) to constrain X=u². For the starting block f=(3X−2)(7X−6)(8X−7), and u=11 is a known check, not a new candidate. Where feasible, certify the rational points by descent, Chabauty and a Mordell–Weil sieve. Require each factor separately to be square. For each new t=A/B>0, count squares in B²+nAB in every 57-term window containing the block.",
    "progress_signal": "A certified point list with no extension closes a whole block shape. A bounded elliptic-point search can produce a certificate but cannot close the shape; unresolved ranks or point lists stay unresolved."
  },
  {
    "idea": "At N=70, join two forced short triples on one progression of fixed step squareclass.",
    "why": "Among six paired spans from the first twelve successive gaps, the shortest is ≤11 and the second shortest is ≤13. Searching both triples at their actual separation is stronger than generating isolated elliptic triples or rescanning four-anchor multiples.",
    "compute": "Start with squarefree 1≤d≤30. For 0<i<K≤11 use Y²=X(X+di)(X+dK). Test torsion and available generator combinations with coefficients in [−32,32], requiring all three factors to be positive rational squares. For 0<i'<K'≤13 and 0<|e|≤69, require X+de, X+d(e+i'), X+d(e+K') to be squares on the same slope. Write X=(p/v)² in lowest terms and count squares in p²+jdv² in every 70-term window containing both triples.",
    "progress_signal": "Fourteen hits give an integer certificate. A rank-zero torsion computation can exhaust its first-triple curve; a bounded positive-rank search excludes only the points tested."
  },
  {
    "idea": "Merge the shifted-equal-product constructions into a finite reverse lift from known square blocks.",
    "why": "This searches for masks with few repeated index sums, which the same-sum sieve need not touch. For paired indices c+r,c+s with rs=K≠0, the product of normalized terms is τ(W+r+s), where τ=a/q+c and W=τ+K/τ. Several pair products can therefore come from one known progression.",
    "compute": "For 0≤c≤56 and 0<|K|≤56², list distinct-endpoint factor pairs in the window. Match at least three pair sums to d+hn, h≠0, at hit indices of a logged short block or the benchmark in [0,56]; two matches fix d,h. For source progression u+vn, set W=hu/v−d. Keep rational roots of τ²−Wτ+K=0 with τh/v a rational square. Reduce τ−c=A/B, B>0. At a proposed endpoint j₀ with C=A+Bj₀>0, count the actual squares C(A+Bj) for 0≤j≤56.",
    "progress_signal": "Thirteen actual hits certify (57,BC,AC). Matching pair products, even at every proposed pair, is not a certificate; an empty lift excludes only the chosen source list."
  }
]
