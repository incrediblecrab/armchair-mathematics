[
  {
    "idea": "Search weighted Mycielski graphs of K_r in increasing cost: symmetric weights, one exceptional core-shadow pair, then seven free weights for r=3. Omit the disjoint K2.",
    "why": "The core clique certifies ω=r, but the shadows force an extra color. The symmetric and exceptional-pair searches need only a cubic and a quintic, respectively. A disjoint edge cannot create a violation that the core lacks.",
    "compute": "Use independent cells X_i,Y_i,Z, with edges X_iX_j and X_iY_j for i≠j, and ZY_i. Form the quotient by counting neighbors in each cell. For symmetric sizes a,b,c, the three-type quotient has polynomial (x−(r−1)a)(x²−rbc)−(r−1)²abx; add r−1 copies of the positive root of x²+ax−ab. With one exceptional pair, keep it separate in a five-type quotient and add r−2 such roots for the ordinary pairs. For seven free weights use the full seven-cell quotient.",
    "progress_signal": "Reject a whole parameter region before isolating roots: if c=|Z| and d=Σ|Y_i|, discard 2d≤(1−1/r)²(2n−c). Deleting Z leaves a weakly perfect graph, and restoring Z increases s⁺ by at most 2cd since the negative squared sum cannot decrease under vertex addition. For a surviving tuple, certify r²s⁺−(r−1)²n²>0 by rational root intervals with multiplicities."
  },
  {
    "idea": "Merge the 7-, 11-, and 15-position circular blow-ups: use positive weights w_i on Z/(4h−1), joining cells at cyclic distance at least h, for h=2,3,4.",
    "why": "These are the same clique-gap construction, regardless of the Kneser or complement presentation. Three cells at 0,h,2h form a clique; four gaps of length at least h cannot fit. Start with seven free weights or the period-five case on 15 positions before the unrestricted 11-cell search.",
    "compute": "Set n=Σw_i and Q_ij=w_j on allowed distances, zero otherwise. The remaining eigenvalues are zero. For 15 positions with period-five weights, split Q by the order-three translation i↦i+5: only two distinct quintic spectra are needed, with the nontrivial one counted twice.",
    "progress_signal": "Search weight ratios, not common scales. For integer weights, isolate the positive roots of Q and certify 9Σλ²>4n². Concentrating weight on a triangle explains approach to equality but does not establish a positive gap."
  },
  {
    "idea": "Search joins of balanced independent parts with one- or two-shadow-layer Mycielski cores, starting with the quartic one-layer case.",
    "why": "Unlike a disjoint union, a join changes both the leading eigenvalue and the clique threshold. The two-layer construction adds a distinct spectral mode while keeping the quotient small even when the clique number grows.",
    "compute": "Use k core indices, core size a, and successive layer sizes b or b,c. Join successive layers across unequal indices; the apex sees the last layer. Join all of this to j mutually joined independent parts of size t, taking j=1 for the one-layer proposal. Then ω=k+j. Form the neighbor-count quotient on the joined parts, core, layers, and apex, aggregating each type: its order is four or five. Add k−1 copies of the positive root of x²+ax−ab or (x+a)(x²−bc)−abx, respectively. Joined-part contrasts contribute only −t.",
    "progress_signal": "First discard 2d≤(1−1/ω)²(2n−u), where u is the apex size and d=jt+k times the last-layer cell size, meaning d=jt+kb or jt+kc. This is the apex-deletion test and avoids chasing the balanced-core limit. On survivors certify ω²s⁺>(ω−1)²n² from the quotient and contrast roots."
  },
  {
    "idea": "Search Godsil–McKay switched weighted 4×4 rook graphs, with equal diagonal weights and freely varying off-diagonal weights.",
    "why": "Switching preserves the entire spectrum while dropping ω from four to three. Every surviving off-diagonal triangle fills a row or column, and no switched diagonal vertex sees all three cells. This gives a fixed clique certificate independent of the weights.",
    "compute": "Let R be the unswitched rook adjacency matrix and D the diagonal matrix of positive cell sizes, with all four diagonal cells equally large. Switch each off-diagonal cell's neighbors among the diagonal cells to their complement. Compute on RD before switching: it has exactly seven positive roots by congruence with R, and the blow-up adds only zeros.",
    "progress_signal": "Start with three heavy off-diagonal cells in one row, then vary the other weights independently. A certificate is the weight table and rational lower bounds for the seven positive roots, counted with multiplicity, whose squared sum exceeds 4(tr D)²/9."
  },
  {
    "idea": "Screen four-layer ternary Hamming-band Cayley graphs by their exact Fourier energy before testing clique feasibility.",
    "why": "There are only O(d) distinct character classes for 4·3^d vertices, and all eigenvalues lie in Q(√3). The four independent layers leave only ω=3 of interest: triangle-free graphs and the ω=χ=4 case are already covered.",
    "compute": "On Z₄×F₃^d use generators (1,B),(−1,−B),(2,C), where B is the all-ones translate of weight band I and C is weight band J. Put K_L(j)=Σ_{k∈L}[z^k](1+2z)^(d−j)(1−z)^j. For layer character h and ternary character y of weight j and coordinate sum r modulo 3, the eigenvalue is 2cos(πh/2+2πr/3)K_I(j)+(−1)^h K_J(j). Group characters by (j,r) and sum only positive squares.",
    "progress_signal": "Only if 9s⁺>4n², certify a triangle by u,v∈B with u+v∈C, and exclude a K4 by proving infeasible u,v,w,−u−v−w∈B with u+v,v+w∈C. The latter is an exact integer feasibility test on counts of the 27 coordinate triples. Both clique tests and the energy sign are required."
  },
  {
    "idea": "Search the tagged 7-cycle Kneser construction separately from ordinary circular blow-ups.",
    "why": "Equal tags delete matchings between otherwise joined cells, so the seven-cell blow-up spectrum is not valid here. The clique number is still exactly three: at most three cycle edges are disjoint, and three such edges can receive distinct tags.",
    "compute": "Use vertices (i,j) with 1≤j≤t_i, t_i≥4; adjacency requires disjoint cycle edges and different tags. Let H record disjointness of the seven cycle edges. Group tags by equal support S_a={i:t_i≥j}, with multiplicity d_a. The quotient blocks are Q_ab=(d_b−1[a=b])H[S_a,S_b]. Add d_a−1 copies of the spectrum of −H[S_a,S_a] for each group. Nested supports bound the quotient order by 28.",
    "progress_signal": "Start with t_0=t_2=t_4=T and the other four sizes equal to 4, which gives just two support groups for T>4. Certify 9s⁺>4(Σt_i)² using both the quotient and tag-contrast contributions before expanding to seven free parameters."
  },
  {
    "idea": "Search prime-order two-band circulants, prioritizing triangles without a K4 and using Fourier lower bounds to limit cyclotomic work.",
    "why": "A gap in the allowed distances can destroy cliques while retaining edges. Clique search has bounded dimension, but the real cyclotomic degree grows with p, making this costlier than the fixed-degree quotients.",
    "compute": "On Z/p take S=±([a,b]∪[c,d]) with p/8<a≤b, b+1<c≤d≤(p−1)/2. Determine ω≤7 by testing cyclic gaps summing to p with every proper consecutive sum in S. For L_j=Σ_{s∈S}exp(2πijs/p), compute s⁺=|S|²+2Σ_{j=1}^{(p−1)/2}max(L_j,0)² in the real cyclotomic field.",
    "progress_signal": "For certified ω, an outward-rounded rational lower bound from even a partial Fourier sum suffices if it exceeds p²(1−1/ω)². Conversely, after mode J the omitted contribution to s⁺/p² is at most 8/J, allowing rigorous rejection without evaluating every mode."
  },
  {
    "idea": "Close the cyclic Steiner block-disjointness branch without enumerating starters or packings.",
    "why": "The entire proposed family with h≥2 is ruled out, not just the 155-vertex seed. Two disjoint blocks have exactly b² blocks meeting both: each pair of points, one from each block, determines a distinct such block.",
    "compute": "Write p=hb(b−1)+1, n=hp, k=(h−1)(p−b), D=n−k. A maximal packing covers all blocks by its meeting neighborhoods. The first neighborhood has size D and each later one adds at most D−b², so n≤D+(ω−1)(D−b²). Hence n(1−1/ω)≥nk/(n−b²). The incidence spectrum gives s⁺=k²+(n−p)(b−1)².",
    "progress_signal": "Since p−b=(b−1)(hb−1), p≤b(hb−1), and 2(h−1)≥h, we have n(n−p)(b−1)²≤2b²k². Thus √s⁺≤k+(n−p)(b−1)²/(2k)≤k+b²k/n<nk/(n−b²). This is an exact exclusion; none of the remaining proposals supplies a certified counterexample."
  }
]
