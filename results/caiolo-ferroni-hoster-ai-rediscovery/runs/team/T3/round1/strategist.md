[
  {
    "id": "H1",
    "idea": "Test densely packed hyperplanes in ranks r=5,6, the first ranks where the gamma polynomial G can be quadratic. On D × F_q, with D={0,...,h-1}, take as bases all r-sets not contained in any of the first m graphs of polynomials of degree at most r-2, ordered lexicographically by coefficient vector. Two graphs meet in at most r-2 points, so this defines a paving matroid.",
    "why": "Each added graph merges uniform hyperplanes without changing any flat below rank r-1. Thus G moves along an affine line as m varies. Gamma-positivity rules out positive zeros of H*, but not a negative discriminant of G: the paper's nonmatroid example has G(t)=4+19t+23t² and discriminant -7.",
    "compute": "For primes 7≤q≤43 and r≤h≤q, start with the flag counts of U_{r,hq}. For each rank set T containing r-1, put S=T minus {r-1}; add m[N_h(S)-binom(h,r-1)N_{r-1}(S)] to its count, where N_b(S) counts chains of subsets of a b-set with sizes S. Other counts are unchanged. Apply inclusion-exclusion and Theorem 4.9 to obtain G=a+bt+ct². Minimize b²-4ac over all integers 0≤m≤q^(r-1): it is quadratic or lower in m, so only endpoints and integers adjacent to an interior vertex need checking.",
    "progress_signal": "A negative minimum gives an explicit parameter tuple, the exact polynomial H*(x)=(1+x)^(r-1)G(x/(1+x)²), and a nonreal-root certificate. A nonnegative minimum rules out every paving matroid with that tested hyperplane-size profile, not just the graph realization."
  },
  {
    "id": "H2",
    "idea": "Delete most of a flat from a projective geometry. For K<W<V=F_q^r, retain the projective points outside W together with those in K.",
    "why": "For the full geometry, the Gaussian binomial [r choose j]_q divided by q^(j(r-j)) tends to 1 in the chain recursion of Theorem 4.1. Consequently q^(-binom(r,2))H* tends coefficientwise to (1+x)^(r-1). All roots approach -1; deleting a flat except for a smaller subflat tests whether breaking symmetry can split a pair off the real axis.",
    "compute": "Use r=6,...,12, q in {2,3,5,11,31,127}, and every 0≤dim K<dim W<r. Flats correspond exactly to subspaces U outside W (not contained in it) or contained in K. Index U by layer dimensions u=(dim(U∩K), dim(U∩W)-dim(U∩K), dim U-dim(U∩W)). For each allowed type v≤u coordinatewise, its multiplicity inside U is q^(sum_{i<j}(u_i-v_i)v_j) times the product of Gaussian binomials [u_i choose v_i]_q. Insert these multiplicities in Propositions 4.6–4.7 to compute H* over the integers without enumerating points.",
    "progress_signal": "Report the dimensions, q, integer coefficients of H*, and the two Sturm variations at infinity for P=H*/gcd(H*,(H*)'). A variation difference below deg P certifies nonreal roots. Full counts throughout the grid would support the conjecture even near this multiple-root limit; numerical imaginary parts near -1 would not count."
  },
  {
    "id": "H3",
    "idea": "Raise the rank of the nonrepresentable Vámos matroid by 2-sums at two marked points. Use the rank-four core N on pairs A,B,C,D whose only four-element nonbases are the pair unions AB, AC, AD, BC, BD. At each mark p_i attach U_{s_i,n_i+1} by a 2-sum. Compare one mark each in A,C against one each in C,D.",
    "why": "The core alone cannot fail because its gamma polynomial is at most linear. After gluing, saturating both attached blocks exposes a specific difference: the marks together with their two unmarked partners form a nonbasis for A,C but a basis for C,D. Unequal block sizes change the weights of flags detecting this dependence, while Theorem 6.6 gives no common interlacer for its deletion summands.",
    "compute": "Take s_i in {2,3,4} and n_i in {s_i,2s_i,64}. For an unmarked core subset S and block occupancies j_i, put J={p_i : j_i≥s_i}. The rank is r_N(S∪J)+sum_i min(j_i,s_i)-|J|. Keep types for which every possible one-element addition raises rank; only j_i<s_i or j_i=n_i can occur in a flat. A subflat type (T,k) with T⊆S and k≤j has multiplicity product_i binom(j_i,k_i). Use Propositions 4.6–4.7 and Sturm-test the square-free part of H*.",
    "progress_signal": "A deficient Sturm count, the marking and block parameters, and the exact H* certify a counterexample. If the grid passes, test H* of the deletion and (1+x) times H* of the contraction at an unmarked B point for a common interlacer by exact root isolation. Failure of that test would identify an obstruction to a deletion-based proof, not a counterexample."
  }
]
