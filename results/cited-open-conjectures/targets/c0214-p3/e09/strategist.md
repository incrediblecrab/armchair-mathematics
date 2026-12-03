[
  {
    "idea": "Test shapes one cell short of an ordinary skew diagram, but with many columns meeting three rows. Take μ=(s), s∈{4,8,16,24}, and λ=(A,B,C) with 12≤A≤48 and A>B>C≥s+2.",
    "why": "Adding (3,2) makes the row starts weakly decreasing, so the completion is ordinary skew and has nonnegative coefficients. A legal filling f of the shifted shape has exactly f(3,3)−f(2,2)+1 completions. The question is whether counting each f once, rather than with this gap weight, exposes a negative slope. No required column inequality is dropped; at least four columns meet all three rows.",
    "compute": "For each s, compute all outer triples in one DP on strict partitions with at most three parts bounded by 48. Grow by one cell, tracking the last row and the number k of row-major descents; adding a cell in a smaller row index creates a descent. From the resulting counts A_k and area d, compute the integer d!·[t]Ω=Σ_k (−1)^k A_k k!(d−1−k)!.",
    "progress_signal": "A negative integer identifies a specific triple; confirm it by finite differences of independently counted fillings. Otherwise report the exact minimum slope by triple-overlap width C+2−s, distinguishing a wide-overlap effect from the previously tested narrow interfaces."
  },
  {
    "idea": "Test two unequal cuts at opposite corners of a dense staircase. In T_N={1≤i≤j≤N}, let ρ(i,j)=(N+1−j,N+1−i) and take μ=α, SD_λ=T_N minus ρ(SD_β). Use N=13,14,15; α∈{(6,4,1),(7,5,2)}; and β≠α with three or four parts, largest part at most 8, and successive gaps at least two.",
    "why": "Either cut alone leaves a straight shape or its order dual, so neither can disprove positivity. Both cuts together give a genuinely skew interval. This tests whether two independently chosen boundaries with several corners can reverse the small staircase slope, rather than merely making it smaller as N grows.",
    "compute": "For fixed N and α, start at the unit vector at α and iterate the proper-inclusion transform Z−I. Implement each zeta transform by adding along one-cell cover edges grouped in cell linear-extension order, then subtract the input. One run gives every β endpoint on at most 2^15 states. With D=lcm(1,…,|T_N|), accumulate D·[t]Ω=Σ_j (−1)^(j−1)(D/j)C_j exactly.",
    "progress_signal": "Retain the minimizing (N,α,β), its full C_j vector, and the two one-cut slopes at the same N. Only a negative two-cut slope, reproduced from filling counts, is a counterexample; beating both controls is not."
  },
  {
    "idea": "Break the regularity of an antidiagonal band while preserving its chain length. Start with 1≤i≤j and 2m≤i+j≤2m+w−1, for m∈{6,7,8}, w∈{6,7}. Delete cells in rows {2,4} or {3,5} on the lowest rank, and independently delete any two nonconsecutive interior rows' cells on the highest rank. Keep both endpoints of each rank.",
    "why": "The lower deletions enlarge the inner ideal and the upper deletions shrink the outer ideal, so the shapes are legal. Isolated deletions leave every cell on a chain of w cells. Thus the perforated bands retain the same reciprocity symmetry as the intact band, but not its regular boundary. Moving the upper holes with the lower holes fixed isolates the effect of their relative positions.",
    "compute": "For each lower mask, count Ω(k) by integer ideal-zeta DP for all upper masks together. With d cells, verify the rank condition and use Ω(1−w−t)=(−1)^dΩ(t). Divide out R(t)=t(t+1)⋯(t+w−1), and also 2t+w−1 if d−w is odd. The result is a polynomial in t(t+w−1) of degree floor((d−w)/2), so that degree plus one positive evaluations suffice to recover it exactly.",
    "progress_signal": "Compare the exact slopes (w−1)!·(Ω/R)(0) across upper masks at fixed m, w, and lower mask: these shapes have identical area and height. Recheck any negative value with the full proper-chain sum without using reciprocity. A positive minimum rules out that mask batch, not the conjecture."
  }
]
