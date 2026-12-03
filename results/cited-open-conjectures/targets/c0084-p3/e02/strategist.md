[
  {
    "idea": "In finite type B, move one Bruhat cover above the second paper’s quadratic-cone family. Start with (n,h)=(5,2), where b=(-1,-3,-5,-4,2) and a=(-2,-3,-4,-1,5).",
    "why": "For v≤a, that paper’s Lemma 2.6 and Theorem 1.5 give q_b(v)+q_a(v)=ℓ(b)−ℓ(a)−2h=1. Since X_a is rationally smooth, q_b(v)=1 throughout I_a. Thus for a cover w of b, q_w(v) equals exactly the number k(v) of reflections sending v into I_w minus I_b. Look for a cover that erases the defect at x but preserves it at a.",
    "compute": "For n=5,6 and 1≤h≤2n−4, enumerate covers w=tb using all n² signed reflections. Build I_b and I_w by subwords. Keep k(a)>0 and x≤a with k(x)=0. Set J=D_R(x)∩D_R(w), where D_R denotes right descents: this is the largest admissible J and gives the fewest eligible neighbors. Count full degrees at every actual upward neighbor of x in I_w∩M_J.",
    "progress_signal": "The filter k(x)=0<k(a) produces a positive witness before any neighbor test. Record the minimum number of eligible positive neighbors; zero, with the complete neighbor-degree list, certifies failure."
  },
  {
    "idea": "In affine D₄, use triality to construct a positive witness that looks like one reflection after folding but is not an ambient reflection.",
    "why": "Label the center 2 and the leaves 0,1,3,4. Triality cycles J={1,3,4}. The folded generator A=s₁s₃s₄ negates three independent root directions, so no conjugate of A is an ambient reflection. A positive witness reached by this move cannot itself detect the defect in one allowed step.",
    "compute": "Enumerate distinct tops w∈M_J represented by at most eight letters in {A,s₂,s₀}, with ambient length ≤15. For triality-fixed x∈I_w∩M_J, test z=gAg⁻¹x for g of at most three folded letters, explicitly checking x<z≤w by subwords. Compute degrees in the full ambient I_w: delete each position of one reduced word per vertex, retain nonreduced deletion products, and count each downward edge at both endpoints.",
    "progress_signal": "Keep q_w(x)=0<q_w(z). Partition the actual eligible upward neighbors into triality orbits and record one defect per orbit, with its members. All orbit defects must vanish; absence of a triality-fixed detector alone is not enough."
  },
  {
    "idea": "Search for a parity obstruction in the crystallographic hyperbolic triangle group with m₀₁=3 and m₀₂=m₁₂=4, taking J={1,2}.",
    "why": "Every reflection reverses length parity. Thus if the positive maximal lifts above a zero-defect x are nonempty but all have x’s parity, none can be an eligible neighbor. Proposition 3.2 gives a reason to test this filter: a nonprincipal dihedral slice has excess degree on just one parity class.",
    "compute": "Enumerate w=u s₁s₂s₁s₂ for minimal right-coset representatives u of length ≤9, then ≤11. Build each full interval and its deletion graph. Mark every positive-defect vertex in M_J with its length parity. Propagate these two parity bits downward along Bruhat covers, retaining one witness for each bit; the bits at x then describe exactly the positive maximal lifts above x.",
    "progress_signal": "Seek x∈M_J with q_w(x)=0 and exactly one bit set, equal to ℓ(x) mod 2. Output reduced words for x,w and the retained positive witness, plus the full degrees of all actual eligible neighbors. A null result excludes this parity mechanism only within the tested bound."
  }
]
