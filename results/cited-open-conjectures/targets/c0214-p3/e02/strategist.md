[
  {
    "idea": "Test shapes with at least four incomparable minima beneath one maximum. Take r ∈ {6,7,8}, n ∈ {2r−3,2r−1}, λ=(n,n−1,…,n−r+1), and μ_i=n−2i+e for 1≤i≤r−3, with e ∈ {−1,0,1}.",
    "why": "Four independent cells beneath a maximum give the order polynomial Σ_{k=1}^t k⁴, whose linear coefficient is −1/30. These shifted shapes retain the incomparable minima and the maximum. The question is whether the intervening row and column comparisons reverse that sign.",
    "compute": "Delete the maximum (r,n) and call the remaining order polynomial R(t). Conditioning on the maximum label gives Ω(t)=Σ_{k=1}^t R(k), hence [t]Ω=Σ_j B_j⁺[t^j]R, with B₁⁺=1/2. For each (r,n), start at the outer diagram with that corner deleted and repeatedly sum over containing diagrams. This gives R(k) for all three inner boundaries at once; there are at most 2¹⁵ states. Interpolate R exactly through its degree.",
    "progress_signal": "Separate the positive and negative contributions to the Bernoulli sum. If the negative total dominates, report λ, μ, the integer values R(0),…,R(deg R), and the resulting negative rational coefficient."
  },
  {
    "idea": "Redistribute a fixed number of cells between two overlapping row ends. Use λ=(9+s−a,8+a,7,5,3), μ=(7,4), with 12≤s≤32 and 0≤a≤⌊s/2⌋.",
    "why": "Beyond column 9 the two rows share exactly a columns. At fixed s, the shape moves from a single chain to a nearly rectangular tail without changing its degree. This isolates the effect of the second row: a sign change cannot be attributed merely to a coefficient shrinking as the shape grows.",
    "compute": "Compute all endpoints in one batch. Initialize A₀ at μ with value 1 and zero elsewhere; iterate Aₖ₊₁(ν)=Σ_{η⊆ν}Aₖ(η) by five coordinate prefix sums, zeroing invalid partitions between iterations. The common bounding grid has 35·21·8·6·4=141120 entries. For each endpoint, d=21+s≤53 and C_j=Δ^j A₀(λ), taking forward differences in k.",
    "progress_signal": "At each fixed s, compare Σ_{j even} C_j/j against Σ_{j odd} C_j/j as a increases from zero. The first strict excess of the even sum certifies a negative linear coefficient; retain that (s,a) and its integer C_j vector."
  },
  {
    "idea": "Test bands of consecutive ranks in the shifted triangle: keep precisely the cells 1≤i≤j with 2m≤i+j≤2m+w−1, for m ∈ {5,6,7} and w ∈ {5,6}. Equivalently, λ_i=max(0,2m+w−2i) and μ_i=max(0,2m−2i).",
    "why": "These bands contain repeated overlapping diamonds ending at the shifted diagonal, rather than a long arm or two blocks joined by one comparison. Every maximal chain has w cells, giving an exact symmetry that makes the whole polynomial inexpensive to test.",
    "compute": "Let d be the cell count. For k=1,…,⌊(d−w)/2⌋+1, count fillings with labels 1,…,k by sweeping weakly increasing row tuples and using prefix sums for the shared-column inequalities. The largest k is 22 and no row has more than 296010 tuples. Purity and order reciprocity give Ω(1−w−k)=(−1)^dΩ(k) and roots 0,−1,…,1−w. These data determine Ω exactly.",
    "progress_signal": "Interpolate Q(t)=Ω(t)/(t(t+1)⋯(t+w−1)). A negative Q(0) certifies [t]Ω=(w−1)!Q(0)<0. Also inspect the reconstructed Ω itself: if every coefficient passes, that strengthens the existing evidence for positivity on these six bands, without settling the conjecture."
  }
]
