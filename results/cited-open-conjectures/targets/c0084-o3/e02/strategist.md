[
  {
    "idea": "Search nonspherical coatoms of the spherical affine G₂ tops, rather than enlarging the translation box. Take J=∅ in all three searches.",
    "why": "Removing one Bruhat layer gives an exact way to create a hidden defect. If w is a coatom of U and b(v) counts reflection neighbors of v in I_U outside I_w, then q_w(v)=q_U(v)+1−b(v). On a regular upper interval of U, a vertex becomes positive precisely when it loses no neighbor; it stays zero precisely when it loses one.",
    "compute": "Take U=max(W_f t^λ W_f), where W_f is the finite G₂ Weyl group and λ has fundamental-coweight coordinates a,b≥0 with 1≤a+b≤3. Test every coatom w that is not itself a double-coset maximum. Build I_U by subword dynamic programming. Generate every downward reflection edge by deleting each letter of one reduced word per vertex, retaining deletion products even when nonreduced. Reuse this graph to compute b for each w.",
    "progress_signal": "Find x≤z≤w with b(z)≤q_U(z), but b(v)=q_U(v)+1 at x and every upward neighbor of x in I_w. Report reduced words for U,w,x,z and the exact (q_U,b) pairs at those vertices; these certify the failure without any coset projection."
  },
  {
    "idea": "Lift the affine C₂ near misses to the crystallographic triangle with m₀₁=m₁₂=4 and m₀₂=∞, testing whether a positive vertex survives after its detecting shortcuts split.",
    "why": "Imposing 02=20 maps this triangle onto affine C₂. Every reduced word downstairs remains reduced upstairs, but two subwords identified by the commutation can now represent different vertices. Thus a positive lift above the base need not be the lift reached by a detecting reflection. Defects must be recomputed, not carried across the quotient.",
    "compute": "Start with w=1012101, x=01. Then take the 15 shortest other logged-type tops of length ≤13 having a zero base below a positive vertex, breaking ties by shortlex. For each top, take the first four distinct upstairs lifts from its lexicographically ordered reduced words, or all if fewer. Build each lifted interval and its complete deletion graph. Test every vertex mapping to a qualifying base, without a descent restriction upstairs.",
    "progress_signal": "Among zero lifts X still below a positive Z, count positive upward reflection neighbors of X. A drop in this count identifies which downstairs shortcuts depended on commutation. Only count zero is a hit: output the lifted top, X, Z, and every upward neighbor of X with its exact defect."
  },
  {
    "idea": "Force a five-vertex A₂ slice in the compact hyperbolic triangle (m_ab,m_bc,m_ac)=(3,6,6), then search one reflection step below its minimum.",
    "why": "With only its apex missing, an A₂ slice has degree 2 at its minimum y and 3 at each intrinsic simple neighbor. If q_w(y)=0, Proposition 3.3 makes both neighbors positive in the full interval. Both have the same length parity as any reflection predecessor x of y, so neither can itself be an upward neighbor of x. The test is whether some other positive neighbor exposes x.",
    "compute": "Enumerate tops of length ≤12 and cache their subword intervals as bitsets. Take nonstandard H=g⟨a,b⟩g⁻¹ with ℓ(g)≤3 and g shortest in g⟨a,b⟩; put r=gag⁻¹ and s=gbg⁻¹. For H-coset minima y of length ≤5, filter for rsy,sry≤w but rsry≰w. This forces exactly the five desired vertices. Compute full degrees for surviving intervals and inspect every reflection predecessor x of a zero-defect y.",
    "progress_signal": "Count forced slices with q_w(y)=0, then count alternative positive upward neighbors at each zero-defect predecessor x. If that count is zero, output w,x,y,ry and the full upward degree list at x. The path x→y→ry certifies a positive vertex above x; the list certifies that none is adjacent to x."
  }
]
