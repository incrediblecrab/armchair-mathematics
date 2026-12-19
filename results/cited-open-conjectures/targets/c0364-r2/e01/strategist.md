[
  {
    "idea": "Look for a rank-five hive polytope of dimension three with exactly three integer hives.",
    "why": "If each boundary partition has one repeated part and three simple parts, each partial flag variety has dimension 9. A stable triple would therefore have quotient dimension 3·9−24=3. This targets cubic growth without assuming stability from the boundary data.",
    "compute": "Pad each partition to five parts. Give its four adjacent gaps exactly one zero and three values in {1,2}; set λ₅=μ₅=0 and determine ν₅ from the size equality, rejecting nonintegral or negative values. Keep triples with exactly three integer hives. Compute the rational affine dimension d of each hive polytope in its six interior coordinates, then count stretched integer hives.",
    "progress_signal": "For d=3, one of M=2,3,4 must give a count outside both predictions: the cubic stretching polynomial agrees with each candidate at 0 and 1, so it can agree with each at most once more. Record the triple, M and both exact hive counts. Conversely, for d≤2, an allowed count at M=2 certifies that triple for every M."
  },
  {
    "idea": "Search two-step, nonrectangular Kostka shapes for a stretched tableau not accounted for by the three original tableaux.",
    "why": "Deleting the largest letter from a rectangle leaves only one possible shape for a fixed strip size. With two distinct row lengths, the strip can be distributed between two corners. This gives a specific place to look for extra tableaux beyond the paper's rectangular theorem.",
    "compute": "Take κ=(p^u,q^v) with 1≤q<p≤6, u∈{1,2}, v∈{2,3} and |κ|≤18. Enumerate decreasing positive contents a of length 4–7 and size |κ|. Count tableaux by memoizing the horizontal-strip chains of Lemma 4.9; retain K(κ,a)=3 and count at M=2,3,4. To return an ordinary LR triple, set D_i=sum_{j>i} a_j and E_i=D_i+a_i. The rows of E/D occupy disjoint columns, so Pieri gives c^{ME}_{MD,Mκ}=K(Mκ,Ma) at every scale.",
    "progress_signal": "If the three degree-one chains are noncollinear as arrays of row lengths, their M-fold sums already give binom(M+2,2) distinct chains. One chain outside their scaled convex hull then forces failure. Report (D,κ,E), M and the exact strip-recursion counts; a fractional vertex alone is not a certificate."
  },
  {
    "idea": "Look for three multiplicity-one intermediate partitions in a three-factor Schur product whose stretched intermediate partitions contribute too much.",
    "why": "This tests branching between ordinary LR products rather than a single Kostka shape. Three intermediate partitions can exhaust the count at M=1, yet a new intermediate partition at M=2 or 3 can contribute several tableaux.",
    "compute": "Choose α,β,γ independently from (x,y) with 1≤y<x≤5, and outputs τ of the total size with at most three parts. Compute H(M)=sum_θ c^θ_{Mα,Mβ} c^{Mτ}_{θ,Mγ}; retain cases with exactly three nonzero unit summands at M=1. Encode the product as one LR coefficient: set L=(β₁+γ₁,β₁+γ₁,γ₁,γ₁,0,0) and N=L+(α₁,α₂,β₁,β₂,γ₁,γ₂). The three components of N/L share neither rows nor columns, so H(M)=c^{MN}_{ML,Mτ}.",
    "progress_signal": "The search is decisive per triple. There are O(M²) possible three-part θ of fixed size, and each rank-three LR factor counts an integer interval of length O(M), so the stretching polynomial has degree at most four. Values at M=0 through 4 certify an entire predicted branch if they match it. Otherwise some M from 2 through 6 misses both branches; the table of θ and its two LR counts gives a reproducible exact certificate."
  }
]
