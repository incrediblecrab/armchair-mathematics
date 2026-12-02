[
  {
    "idea": "Test a large maximal-label block after a small mixed prefix: take M with multiplicities (a,b,c,r), where (a,b,c) runs over the six permutations of (1,2,3) and 8 ≤ r ≤ 32.",
    "why": "At fixed final ee, different prefix trees can contribute different oe distributions. A large terminal block tests whether their sum loses real-rootedness. The paper's interlacing theorem concerns internal-node counts, not these parity profiles.",
    "compute": "Let F = Σ x^ee y^oe z^o, with o the number of odd-outdegree vertices; start with F=x for the lone root. For a block of size s, replace F by [u^s]F(X,Y,Z), where X=x+uYZ, Y=y+uXZ, Z=z+uXY. These equations separate appended forests by parity of their number of roots: an even-level, even-degree vertex contributes X=(x+zuY)/(1-u²Y²), and an odd-degree vertex at either level contributes Z=z+uXY. Cache the series through u^32. From each monomial x^A y^B z^C, add its coefficient to row floor(A/2), column floor(B/2).",
    "progress_signal": "For each nonconstant row P, form Q=P/gcd(P,P'). A Sturm count V(-∞)−V(+∞) < deg Q is decisive. Record the ordered multiplicities, row index, integer coefficients, and two variation counts."
  },
  {
    "idea": "Test whether the position of a single repeated label breaks a row in an otherwise all-distinct multiset: use a singleton blocks, one doubleton, then b singleton blocks, with a,b ≥ 2 and a+b+2 in {24,25,40,41}.",
    "why": "Moving the doubleton by one position changes the enumerator even at fixed total size. In the notation below, D B₂−B₂ D = xyz(x∂x+y∂y+z∂z). This gives an explicit change to compare across adjacent placements rather than assuming block order is immaterial.",
    "compute": "Singleton insertion is D=yz∂x+xz∂y+xy∂z: the parent changes degree parity and the new child is a leaf. The u² coefficient of the forest substitution gives B₂=(D²+E)/2, where E=x(y²+z²)∂x+y(x²+z²)∂y+z(x²+y²)∂z. Compute D^b B₂ D^a(x) in integer arithmetic for every placement and extract every nonzero row.",
    "progress_signal": "For a degree-d row with coefficients c_j, a strict log-concavity violation in c_j/binom(d,j) gives a three-coefficient Newton certificate. Apply the square-free Sturm test to the remaining rows; a change in interlacing between placements alone is not a counterexample."
  },
  {
    "idea": "Test cumulative effects of many short blocks in rows near maximal ee: repeat (2,3) or (3,2) exactly k times, 3 ≤ k ≤ 200, and take i=floor(5k/2)−d for d in {4,6}.",
    "why": "These rows keep degree bounded while the number of block insertions grows. A collision of reciprocal root pairs can therefore be detected by a quadratic or cubic even for a tree with 1,000 edges.",
    "compute": "Use the block substitution above, discarding monomials with exponent sum B+C>14 in y,z. This is exact: each expansion x→yz, y→xz, or z→xy never decreases B+C. At size N, ee≡N+1 and oe≡N modulo 2 by summing outdegrees on each level parity, so the target has B+C=2d for even N and 2d+2 for odd N. The seed and substitution are symmetric in y,z, hence the row P satisfies P(t)=t^d P(1/t). Compute H(s)=t^(−d/2)P(t) in s=t+1/t.",
    "progress_signal": "All nonzero roots of P are real exactly when all roots of H lie in (−∞,−2]. For a quartic row with coefficients (a,b,c,b,a), H(s)=as²+bs+c−2a, so b²−4a(c−2a)<0 is an immediate certificate. Otherwise count the square-free roots of H in (−∞,−2], including the endpoint; report any deficit with k, block order, i, and P."
  }
]
