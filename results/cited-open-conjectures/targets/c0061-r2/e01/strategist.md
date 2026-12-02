[
  {
    "idea": "Widening an internal gap from 2 to 3 or 4 may break a cancellation that holds for the all-gap-2 staircase. Test every gap pattern through n=6, not just partitions below a size cutoff.",
    "why": "In the finite symmetrizer, each term of ∏_{i<j}(x_i+t x_j) has exponent vector r with 0≤r_i≤n−1. Across a gap of at least n, the entries of λ+r cannot cross or tie. Widening that gap further only translates the corresponding Schur labels. Thus gaps 2 through n suffice to test every λ at fixed rank, after normalizing λ_n=0.",
    "compute": "Set δ=(n−1,…,0). Precompute counts of factor choices by (r,k), where k counts right-endpoint choices. For each gap pattern, discard λ+r with ties; otherwise sort it decreasingly to β and add the count with the sorting sign to (μ,k)=(β−δ,k). At n=6 this takes 2^15 factor choices once and 5^5 gap patterns. Then test all {2,3} gap patterns at n=7.",
    "progress_signal": "For a hit, report n, λ, μ, k and the even-minus-odd count: it is exactly [t^k s_μ]P_λ(−t). A clean run through n=6 rules out those ranks for arbitrarily large parts."
  },
  {
    "idea": "At higher rank, look just outside the rectangular Schur label for λ=2δ. Test μ=(n−1,…,n−1)+a, for example a=(2,1,0,…,0,−1,−2).",
    "why": "Choosing t x_j in every factor gives exponents (n−1,…,n−1)+δ, spaced only one apart. Reversing a few choices can therefore produce odd sorting permutations. Near the rectangle these compete with positive terms, but their counts remain cheap to compute even when enumerating all tournaments is infeasible.",
    "compute": "Take weakly decreasing integer a of sum zero and total positive part ≤h. Put M=n(n−1)/2 and F=∏_{i<j}(1+u y_i⋯y_{j−1}), since reversing edge (i,j) adds e_i−e_j. For each permutation w let D_i be the first-i partial sum of w(a+δ)−δ, for i<n. The exact Schur coefficient is t^M Σ_w sign(w)[y^D]F(y,1/t). Prune permutations whenever a prefix leaves [0,h]: negative prefixes contribute zero, and sorted a+δ maximizes every prefix. Precompute F truncated at y_i^{h+1}; test h=2 through n=12 and h=3 through n=10.",
    "progress_signal": "A negative signed count at u^m certifies a negative coefficient at t^(M−m). The largest proposed table has only 4^9 exponent vectors and serves every target a at that rank."
  },
  {
    "idea": "Search for a negative total in one parity of t-degrees by comparing two exact specializations, rather than guessing the offending degree.",
    "why": "Write C(t)=[s_μ]P_λ(−t) in n variables. At t=1 the symmetric factor ∏_{i<j}(x_i+x_j)=s_δ gives C(1)=[s_μ](s_{λ−δ}s_δ), a Littlewood–Richardson coefficient. At t=−1, C(−1)=[s_μ]m_λ. Nonnegativity requires |C(−1)|≤C(1), so targets with several same-sign contributions to [s_μ]m_λ are worth testing first.",
    "compute": "At n=8,9 take λ_n=0 and test both constant gaps 2 and gaps repeating (2,2,3). Compute all C(−1) by sorting λ+πδ for the n! permutations π: discard ties and accumulate sign(π) times the sorting sign at μ=sort_desc(λ+πδ)−δ. Compute exact Littlewood–Richardson counts for the 100 largest |C(−1)| targets per profile.",
    "progress_signal": "If |C(−1)|>C(1), then (C(1)−|C(−1)|)/2 is an exact negative sum of coefficients of one parity. Reconstruct just that target from the finite symmetrizer to isolate a negative degree. Passing the endpoint test does not imply coefficientwise positivity."
  }
]
