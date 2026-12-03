[
  {
    "idea": "Test G₂(4) on the 416 cosets of its sporadic subgroup J₂.",
    "why": "J₂ misses elements of orders 13 and 21. Their cyclic tori have normalizer orders 78 and 126, respectively, so their generators contribute 12/78 + 12/126 = 68/273 to δ. That leaves exactly 13/525 before reaching the proposed bound.",
    "compute": "Use the published J₂ → G₂(4) class fusion, or evaluate class representatives in the ATLAS degree-416 permutation representation. List every omitted G₂(4) class with its centralizer order, keeping classes of the same element order separate.",
    "progress_signal": "Recover 68/273 from orders 13 and 21. The action is a counterexample exactly if the reciprocal-centralizer sum over all other omitted classes is strictly below 13/525."
  },
  {
    "idea": "Test PSU₂ₘ(q) on unordered orthogonal decompositions into two nondegenerate m-spaces, starting with (m,q) = (2,3), (3,2), (2,4).",
    "why": "An element can fix a decomposition by exchanging its summands even when it fixes neither summand. The first target, PSU₄(3), has order 3,265,920, just outside the catalogue cutoff, and this action has degree 2,835.",
    "compute": "Write U_d for the full unitary isometry group. From U_m class representatives A,B,C, form diag(A,B) and the block matrix [[0,I],[C,0]]. These exhaust the summand-preserving and summand-exchanging possibilities up to conjugacy. Retain determinant-one matrices and deduplicate by ambient elementary divisors. For the resulting U₂ₘ classes x, compute P = (q+1) Σₓ 1/|C_U₂ₘ(x)| using unitary centralizer orders.",
    "progress_signal": "The decomposition stabilizer realizes every unitary determinant, so SU₂ₘ is transitive on these decompositions; its central scalars act trivially. Thus P is the exact fixed-point proportion for PSU₂ₘ. A class list with P > 236/325 certifies a counterexample."
  },
  {
    "idea": "Test the Higman–Sims group HS on the 100 vertices of its graph, using only the Witt design and the vertex stabilizer M₂₂.",
    "why": "Every prime dividing |HS| already divides |M₂₂|. The design measures what prime divisibility cannot: how often a stabilizer element fixes only the chosen vertex.",
    "compute": "Fix two Golay coordinates pointwise in M₂₄ to obtain H = M₂₂. Delete those coordinates from the octads containing both to obtain 77 hexads on 22 points. For each of the 443,520 elements h of H, compute j = 1 + (fixed points on the 22 letters) + (setwise-fixed hexads), and tally N_j. These are precisely the fixed vertices of h in the degree-100 action.",
    "progress_signal": "Check ΣN_j = |H| and ΣjN_j = 3|H| from the three H-orbits. Counting each element with a fixed vertex with weight 1/j at each such vertex gives δ = 1 − Σ(N_j/j)/|H|. The histogram certifies a counterexample exactly if 325 Σ(N_j/j) > 236|H|."
  }
]
