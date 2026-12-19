[
  {
    "idea": "Cut the 352 mixed rank-four tops before extending the lift parameter. Use J=∅ throughout.",
    "why": "This has the best starting data: 14,252 bases already have positivity above but no positive cover. A cut can remove their rise-three detectors or make those detectors zero. It can also repair some of the 5,760 lifted bases that became positive. None of the parent results is a counterexample.",
    "compute": "In the star with commuting leaves a,c,d and order-four bonds to b, use the mixed lifts H of (babc)^k bab and (bcba)^k bcb, 2≤k≤6. Deduplicate cuts w≤H at depths j=1,2, then 3, skipping previously exhausted tops. Put b(v)=|N_H(v)∖I_w|, counting all reflection neighbors. Then q_w(v)=q_H(v)+j−b(v). Start with the 96 lifted near misses, then test the other bases. Require b(v)=q_H(v)+j at x and every surviving upward neighbor, including formerly zero neighbors. Independently search above x along covers for z with b(z)<q_H(z)+j.",
    "progress_signal": "Count cuts that leave x zero and neutralize every old detector, distinguishing those that create a new detector from those that lose all positivity above x. Certify a hit by reduced words for w,x,z, a cover chain from x to z, and direct degrees at z, x and every upward neighbor of x."
  },
  {
    "idea": "Lift the two affine G₂ near-miss seeds across a weakened braid, then cut the lifted tops.",
    "why": "The shorter seed keeps the first search small. The length-46 seed has two known rise-three detectors in the same mirror direction. Changing the group tests whether those detectors survive; cutting afterward can repair a base whose defect increased. Neither search repeats the affine exclusion.",
    "compute": "Start with h=1212012120121201212012121 and x₀=201201201201201212. Lift reduced expressions of h by right-descent recursion into triangles with (m₀₁,m₀₂,m₁₂)=(2,6,6), (2,∞,6) or (6,3,6), deduplicating upstairs tops H. Test cuts of depths 0,1,2 and prioritize length-preserving lifts of x₀. In the infinite-bond case, nonreflection in the (2,4,6) quotient can rule out an edge, not establish one. For the larger seed h=(01212)⁹1, x₀=212(012)¹¹, start with the unchanged word in (6,3,6); only the upper ten layers are needed for length-36 bases. Count all upward edges by reversing single-letter deletions, retaining nonreduced deletion products.",
    "progress_signal": "Find a lift and cut with a zero base, neither original detector still detecting, and positivity still above. It is a hit only if every upstairs upward neighbor has degree ℓ(w), regardless of its projection or rise; report their degrees and an explicit positive z≥x."
  },
  {
    "idea": "Enlarge mixed lifts by inserting the kernel word cd, rather than cutting them.",
    "why": "A reduced insertion gives a top outside the exhausted length-preserving family. The old interval remains available, so exact neighbor gains give a cheap filter before checking new vertices.",
    "compute": "In the same star, split a reduced expression of a mixed lift H=pr of (babc)^k bab, 2≤k≤6, and form w=p(cd)r. Deduplicate and keep ℓ(w)=ℓ(H)+2. For v≤H let g(v)=|N_w(v)∖I_H|; then q_w(v)=q_H(v)+g(v)−2. Start with bases having no positive cover. Require g(v)=2−q_H(v) at x and all its old upward neighbors, then test every new upward neighbor directly. As a separate small symmetric family, take w=p(cd)σ(p)⁻¹ with p=(babc)^k bab, k=2,3,4, and σ exchanging c,d; reduce these identity-projecting tops before testing.",
    "progress_signal": "The useful intermediate case is a zero base gaining exactly two neighbors while every old detector becomes zero. Record whether a new neighbor detects positivity; if none does, certify a positive z≥x independently by cover reachability and direct degree."
  },
  {
    "idea": "Search one cover below a degree increase selected by a two-arm dihedral slice.",
    "why": "A truncated slice supplies a specific candidate positive vertex, making this more selective than scanning unrestricted hyperbolic tops. The decisive counts must still be ambient: a slice degree alone is not a certificate.",
    "compute": "Use m_ab=m_bc=4, m_ac=3 and ℓ(w)≤20. First take (r,s)=(gag⁻¹,gbg⁻¹) with ℓ(g)≤3. For a coset minimum p of length ≤3 require rsrp,srsp≤w but rsrsp≰w. Test y=rp,sp of defect zero and z=rsp of positive defect. For the infinite-dihedral version use (r,s)=(a,bcb), ℓ(p)≤6: require both alternating length-k words times p below w and neither length-(k+1) word times p below w, for k=2,4,6. Test y=p and z=rp,sp directly. The same k=2 test applies to (r,s)=(a,cbc) in (m_ab,m_ac,m_bc)=(3,6,6), skipping logged triples.",
    "progress_signal": "Retain an ambient zero y with an ambient positive upward neighbor z. For each cover x⋖y, count all upward reflection neighbors of x. A zero x with no positive neighbor gives the short certificate x⋖y→z and the full degree list at x."
  },
  {
    "idea": "Extract intrinsic rank-three tops from already computed ambient intervals.",
    "why": "Restriction can remove a detecting reflection. The ambient data select promising tops cheaply, but both order and degree must be recomputed in the intrinsic principal interval.",
    "compute": "Start in (m_ab,m_bc,m_ac)=(4,6,2) with tops H of length ≤20 having zeros below positivity. The kernel of c-parity has generators a,b,r=cbc and orders m_ab=m_ar=4, m_br=3. Rewrite each vertex as gc^j; for each j take the intrinsic Bruhat maxima w of {g:gc^j≤H}. A second source is the mixed star: slice I_V for V=(babcbabd)^n bab, n=2,3,4, by K=⟨b,a,cdbdc⟩ of type (4,4,∞), translate each slice to its intrinsic minimum, and take its intrinsic maxima. Deduplicate w and build each [e,w] intrinsically by subwords.",
    "progress_signal": "Look for an intrinsic cover x⋖y between zeros where y has a positive upward neighbor z but x has none. Report intrinsic words and degrees in [e,w], not degrees in the ambient slice or its union with another component."
  },
  {
    "idea": "Test the eight shared-braid tops in I₂(4) *_{⟨b⟩} I₂(6) before a broader amalgam search.",
    "why": "This is a low-setup test distinct from the logged free product: the common reflection b commutes with both long blocks, but not with the short flanks.",
    "compute": "Set m_ab=4, m_bc=6, m_ac=∞, A=aba and C=cbcbc. Reduce w=(AC)^i a(CA)^j b(cbc)(AC)^k for i,k∈{0,1}, j∈{1,2}, starting with the shortest. Use amalgam normal forms for equality, subwords for I_w, and reversed deletions for all reflection edges. Mark positive vertices, then distinguish zeros with and without a positive upward neighbor.",
    "progress_signal": "A cover from an undetected zero to a detected zero gives a witness. If no such cover occurs, report how many zeros actually lay below positivity; that distinguishes a failed detector-hiding mechanism from a family that never produced the prerequisite."
  },
  {
    "idea": "Use a reduced-word automaton to make an exact affine search beyond the enumerated B₃ region.",
    "why": "This has the highest setup cost but can test unbounded translation parameters. Unlike another bounded C₂ or G₂ scan, it can address fresh B₃ tops without relying on the unavailable solver inputs.",
    "compute": "Read a reduced word for w while a second automaton reads a selected reduced subword for v. Track both finite Weyl parts in the states and translation increments and lengths as integer weights. The semilinear path-weight image gives a Presburger predicate for v≤w. For each positive finite root α, count the integer k with t_(kα∨)s_αv≤w by partitioning the finite one-dimensional fiber into disjoint arithmetic progressions. Sum those counts for d_w(v). Query for a positive z≥x with x and all its upward neighbors zero. Start in the a=8 B₃ shell outside the tested parents and coatoms before allowing unbounded a.",
    "progress_signal": "First reproduce the logged B₃ degrees on overlapping tops. Replay any satisfying model by subwords and a complete neighbor-degree table; count an exclusion only for the parameter region covered by a retained formula and checkable unsatisfiability certificate."
  }
]
