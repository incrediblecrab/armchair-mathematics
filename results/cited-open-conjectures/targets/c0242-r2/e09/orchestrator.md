{
  "action": "deepen",
  "reason": "Five is the minimum possible support size. The reflected case is settled, but the unrestricted case can be searched without a central-band cutoff: after reflection, the first three sites lie in the left half, and they uniquely determine the last two. The same search covers five jumps.",
  "hypothesis": {
    "idea": "Search for a nonreflected five-site counterexample just beyond the reported verification range, using a graph of compatible binomial coefficients to prune triples exactly.",
    "why": "Write B_i=C(N,b_i) for five ordered sites. Vandermonde cancellation requires B_i∏_{h≠i}|b_i−b_h| to be independent of i. In each ratio B_i/B_j the shared distance cancels, so its reduced numerator and denominator are each at most N³. Thus the first three sites must form a triangle in the compatibility graph on 0,…,⌊N/2⌋.",
    "compute": "Start with rows 8192≤N≤8256, testing supports at n=N and jumps at n=N+1. For each left-half i, scan j>i until C(N,j)/C(N,i)>N³; this raw ratio is monotone, but a failed reduced-fraction bound only skips that edge. For each triangle b₀<b₁<b₂, interpolate Q(b_i)=1/[B_i∏_{h≤2,h≠i}|b_i−b_h|]. The missing sites must be the roots of Q, since Q(X)=(X−b₃)(X−b₄)/D for the common product D. Require integer roots b₂<b₃<b₄≤N and recheck all five products. Alternating site parity gives a candidate support; common parity gives candidate alternating jumps. Reconstruct each nonconstant profile and compute its four exact forward differences of order n−3 as the certificate. If there is no hit, report the completed row range and triangle count."
  }
}
