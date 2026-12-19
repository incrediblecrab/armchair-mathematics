[
  {
    "idea": "Test ²F₄(8) on the lines of the Ree–Tits octagon, then extend to q = 2^(2m+1), m ≥ 1.",
    "why": "This is the same line action that attains 89/325 for the Tits simple group at q = 2. Equality is not a counterexample, but it singles out a specific stabilizer and makes q = 8 the first new test.",
    "compute": "Take the parabolic P with [P:B] = q+1. In Malle’s table, form π = Ind_P^G(1) from five principal-series rows: the trivial row, the other linear label trivial on the retained reflection, and all three two-dimensional Weyl labels. Using Shinoda’s class multiplicities, sum M_i/c_i over all classes where π vanishes, with c_i the element centralizer order. Include mixed classes. An independent exact route averages the fraction outside the Weyl translates of the Levi tori over the maximal-torus types, using rank-four Smith forms for intersections.",
    "progress_signal": "Check π(1) = (q²+1)(q³+1)(q⁶+1) to distinguish the line action from the point action. At q = 8, the zero columns, their multiplicities and centralizers, and their sum A/B certify a counterexample exactly if 325A < 89B."
  },
  {
    "idea": "Test Ly and Th acting by conjugation on their involutions.",
    "why": "These are the cheapest remaining sporadic tests: each group has one involution class, and its ordinary character table alone suffices. The same test already gives 11521/21945 > 89/325 for J1.",
    "compute": "An element g fixes an involution exactly when C_G(g) has even order, by Cauchy’s theorem. Thus δ is the sum of 1/c over conjugacy classes with odd centralizer order c. In GAP use Sum(Filtered(SizesCentralizers(CharacterTable(name)), IsOddInt), c -> 1/c).",
    "progress_signal": "Return the odd-centralizer class labels and orders, retaining repeated orders for distinct classes. Their reciprocal sum is the exact proportion, not merely a bound from odd-order elements."
  },
  {
    "idea": "Check the three Fischer 3-transposition actions using their rank-three permutation characters.",
    "why": "Three ordinary-table scans settle all three candidates. Unlike the single-involution-class test, an element must commute with a distinguished involution, not just any involution. For Fi24′ the distinguished involutions lie in the overgroup Fi24.",
    "compute": "Use the coset characters for (Fi22, 2.PSU6(2)), (Fi23, 2.Fi22), and (Fi24′, Fi23). Their constituent degrees are respectively (1,429,3080), (1,782,30888), and (1,57477,249458). Sum the identified constituent rows columnwise and add the sizes of exactly the zero columns to obtain D.",
    "progress_signal": "Verify character degrees 3510, 31671, and 306936. For each action the zero-column list gives an exact comparison 325D versus 89|G| without constructing the permutation domain."
  },
  {
    "idea": "Test PSL_d(q) on projective points, prioritizing the negative cubic determinant correction at (d,q) = (9,4).",
    "why": "Projective points suffice: every derangement there also deranges on any proposed scalar-block refinement. The nearby value 2/7 at (3,4) is above the bound. In fact all d = 3 cases are settled: with T = q²+q+1, irreducible norm-one eigenvalues give δ = (T−gcd(3,q−1))/(3T).",
    "compute": "A lift in SL_d(q) deranges exactly when it has no eigenvalue in F_q. Put E_Q(t) = ∏_{i≥1}(1−t/Q^i), whose degree-j coefficient is (−1)^j/∏_{i=1}^j(Q^i−1). Determinant filtering gives δ = [t^d](E_q(t)^(q−1)/(1−t)) + Σ_{r|gcd(d,q−1), r>1} φ(r)[t^(d/r)]E_{q^r}(t)^((q−1)/r). Truncate throughout; only rational arithmetic is needed.",
    "progress_signal": "Recover 2/7 at (3,4). When gcd(d,q−1) = 3 and d ≡ 3 mod 6, the only correction is cubic and negative. Record d, q, and the full coefficient sum A/B; the correction alone does not establish 325A < 89B."
  },
  {
    "idea": "Test Sp(2m,2) on plus-type quadratic refinements, starting with m = 4, 8, 16.",
    "why": "The plus-type hyperplane proposal is the same action. At m = 16 prime-order derangements have mass only 2048/65537, but composite orders are decisive. The full proportion can be computed by subspace type rather than by enumerating the group.",
    "compute": "Fix a minus refinement Q. Every symplectic element fixes some refinement. For h in O(Q), its fixed refinements are Q+B(v,·) for v in F = ker(h−I); all are minus exactly when Q vanishes on F. Double counting gives δ = E_{h in O(Q)}[2^(−dim F) 1_{Q|F=0}]. Evaluate by summing over embeddable subspace types T of dimension t: each contributes Σ_i S_i(T)(−1)^(t−i)2^(binom(t−i,2)−i)/|O(T)|, where S_i counts totally singular i-subspaces. This is subspace Möbius inversion; Witt extension supplies the denominator.",
    "progress_signal": "Recover 3355/10368 at m = 3 before increasing the rank. The type contributions and their rational sum certify the full proportion, including composite orders."
  },
  {
    "idea": "Sieve the finite remaining cases of A_(3m) on unordered partitions into three blocks of size m.",
    "why": "For m ≥ 72, disjoint long-cycle events already give δ ≥ floor(m/12)/m + 2 floor((m−2)/3)/(3m) > 89/325. Below 72, apply the exact long-cycle sieve before paying for cycle-type enumeration.",
    "compute": "First sum 1/L for lengths 3m/2 < L ≤ 2m coprime to 6 and lengths 2m < L ≤ 3m−2 not divisible by 3. If inconclusive, enumerate even cycle types. A type fixes a partition exactly if its parts fit three bins of sum m, or a submultiset of sum m contains every odd part, or every part is divisible by 3. These test the three possible induced actions on blocks. Sum 2/∏_j(j^a_j a_j!) over types failing all three tests.",
    "progress_signal": "Skip m = 2 (δ = 23/45) and m = 5. For m = 5 the disjoint masses from an 11-cycle, a 13-cycle, a 9-cycle except type (9,3,3), and type (8,4,3) already give 1/11+1/13+8/81+1/48 > 89/325. Only unresolved parameters need a full sum."
  },
  {
    "idea": "Scan A_n on k-subsets only for 2 ≤ k < 89n/325, using parity-aware subset-sum dynamic programming.",
    "why": "This includes the proposed n ≥ 5k range without duplicating it. Complementation reduces to k ≤ n/2; cycles longer than n−k give δ ≥ k/n, and the singleton action has δ ≥ 1/3. The remaining search is cheap for fixed small k but exponential in k.",
    "compute": "Track reachable cycle-length sums B up to k. Let F(m,B,p) be the probability that a uniform permutation on m remaining letters has parity p and leaves k unreachable. Return zero if k is in B; otherwise F(0,B,p) is 1 for even parity and 0 for odd. Average over the uniform length j of the cycle containing the least letter, updating to (m−j, (B ∪ (B+j)) ∩ [0,k], p+j−1 mod 2). Then δ = 2F(n,{0},0).",
    "progress_signal": "Recover 2789/6480 at (n,k) = (9,2). For any new parameter, D = n!F(n,{0},0) is the even derangement count; the strict certificate is 650D < 89n!."
  }
]
