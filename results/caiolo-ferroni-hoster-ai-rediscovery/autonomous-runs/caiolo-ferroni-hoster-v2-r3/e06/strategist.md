[
  {
    "idea": "Search nonprincipal single-element extensions of the rank-six wheel matroid for a negative quadratic discriminant.",
    "why": "The paper’s nonmatroid example has gamma polynomial 4+19t+23t² and misses real-rootedness by just 7: 19²−4·4·23=−7. A modular cut gives a way to target that inequality within matroids: the new point lies in the closures of several flats without lying in the closure of their intersection.",
    "compute": "Take the cycle matroid of a hexagon with a hub and six spokes. Generate modular cuts from disjoint flat pairs of ranks (3,3) or (2,4) whose join has rank five; the two alternating matchings of the hexagon give an explicit starting pair. Close upward and under intersections of modular pairs, discard principal cuts, and test up to 32 inequivalent cuts per rank pattern. For cut C the extension rank is r(X∪{e})=r(X)+1−1[cl(X)∈C]. Enumerate its flats on 13 edges/elements and compute G=g₀+g₁t+g₂t² by Theorem 4.9.",
    "progress_signal": "Minimize the exact ratio g₁²/(4g₀g₂) among cases with g₂>0. A ratio below one, together with the generating flat pair and integer gamma vector, certifies a counterexample. A ratio equal to one is a real double root, not a failure."
  },
  {
    "idea": "Test asymmetric integer dilations of the Vámos rank function, where five overlapping pair constraints persist above rank four.",
    "why": "The ordinary Vámos matroid is sparse paving and already excluded. Dilation moves its dependencies below hyperplane rank: the five constrained pairs of blocks have rank 3k in rank 4k. Enlarging two inequivalent blocks separately changes flag counts while retaining the Vámos violation of Ingleton’s inequality.",
    "compute": "Use blocks A,B,C,D of sizes n=(2k+a,2k,2k+b,2k). Set p(∅)=0, p(singleton)=2, p(pair)=3 except p(CD)=4, and p=4 on larger sets. The natural matroid of the integral polymatroid kp has rank min_S(kp(S)+Σ_{i∉S}c_i) on occupancy vector c. Test k=2,3 and a,b∈{0,4,32}. At a flat each block count is below 2k or is the whole block, so there are at most 7⁴ types. For flat types c≤d use Z_cd=∏ᵢ binom(nᵢ−cᵢ,dᵢ−cᵢ) in the log’s Wb inversion.",
    "progress_signal": "At k=2 look for a cubic G with negative discriminant. At k=3 use Sturm on G/gcd(G,G′): fewer real roots than its degree certifies failure. Report the integer tuple and polynomial; loss of a common separator alone does not count."
  },
  {
    "idea": "Compare binary and ternary simplicial matroids in which a projective-plane triangulation sits strictly below hyperplane rank.",
    "why": "The ten face boundaries of a triangulated real projective plane have rank nine over F₂ but ten over F₃. Attaching overlapping tetrahedral boundaries puts that field-sensitive dependency inside lower intervals, rather than changing just a circuit-hyperplane at the top.",
    "compute": "On vertices {∞}∪Z/5 take the ten triangles {∞,i,i+1} and {i,i+1,i+3}, with indices modulo five. Set Q={∞,0,1,3}; add a vertex z and all six triangles {z,u,v} for pairs in Q. Test this complex and each variant adding one missing triangle on the original six vertices. Use oriented edge-by-triangle boundary columns over F₂ and F₃: 22 matrices, each with at most 17 columns. From subset ranks build flat covers, label each by its least new element, and compute G by counting maximal chains by number of ascents, forbidding consecutive ascents and a final ascent (§6.1 and Theorem 4.9).",
    "progress_signal": "Check the core ranks 9 and 10 first. For each full matrix compare the degree of the squarefree gamma polynomial with its Sturm count on the whole real line. A deficit identifies a field and face list to certify independently by incidence inversion; differing gamma vectors between fields do not by themselves refute the conjecture."
  }
]
