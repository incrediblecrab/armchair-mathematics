[
  {
    "idea": "At n=16, test whether the even half of a complement is a union of double cosets of H=AGL(4,2), acting on the 16 points of F₂⁴.",
    "why": "H consists of even permutations, and every nonidentity element moves at least eight points. Thus H itself avoids both forbidden differences between centers: a 3-cycle and a double transposition. Double cosets are the affine-equivalence classes of four-bit permutations, so the search need not enumerate 16! elements.",
    "compute": "Use affine-equivalence representatives, checking that their double-coset sizes sum to 16!. For each odd representative g and even double coset D, set M[g,D] to the number of the 120 transpositions t with tg in D, applying t first. Solve Mx=1 with binary x. These counts are constant on the double coset of g because transpositions are conjugation-closed.",
    "progress_signal": "A binary solution gives an explicit E via the selected representatives. Recompute the integer row sums: all ones certify that E covers every odd permutation exactly once, so Y=E ∪ E(1 2) tiles S₁₆. Infeasibility excludes only this symmetry assumption."
  },
  {
    "idea": "At n=36, test a systematic code: the order of symbols 1 through 34 determines the two slots occupied by 35 and 36.",
    "why": "There are exactly 34! messages, the required number of even centers. For each unordered slot pair, exactly one ordering of 35 and 36 makes the result even. This enforces the correct size without assuming any group symmetry.",
    "compute": "For a message σ, let dᵢ count symbols smaller than i to its right. For r in {11,13,17,19}, choose the slot pair of zero-based lexicographic rank (Σ dᵢrⁱ) mod 630. Insert 35 and 36 in the even order to obtain Eᵣ. First try 3-cycles and double transpositions on explicit centers and decode the result. For any surviving r, encode two distinct messages whose encoded words disagree in at most four positions as a proof-producing SAT instance.",
    "progress_signal": "One colliding message pair eliminates r. A checked UNSAT proof certifies minimum Hamming distance at least five. Since the only nonidentity products of two transpositions are 3-cycles and double transpositions, the 630·34! products t e are then distinct and exhaust the odd permutations; Eᵣ ∪ Eᵣ(1 2) is the explicit complement."
  },
  {
    "idea": "At n=25, test a nonlinear finite-field rule that selects one permutation from each right coset of the square-slope affine group, rather than taking unions of cosets.",
    "why": "Over F₂₅, the maps y ↦ ay+b with a a nonzero square form a group of order 25·12=300, exactly the number of transpositions. An affine normalization therefore gives a candidate Y of exactly the right size; only uniqueness of products remains to test.",
    "compute": "Use F₂₅=F₅[z]/(z²−2), where z is a nonsquare. For r in {1,2,3} and k in {7,11}, put u=π(0)+Σₓ xʳπ(x) and v=Σₓ x(π(x)−u)ᵏ. Select π when u=0 and either v is in {1,z}, or v=0 and π(1)−π(0) is in {1,z}. Under affine postcomposition, u becomes au+b and v becomes aᵏv. Since gcd(k,12)=1, the rule selects exactly one representative per coset, including on the fallback branch. Normalize sample permutations and test their 3-cycle and double-transposition neighbors first; for survivors, encode the same collision test over an unrestricted 25-entry permutation using finite-field lookup tables and SAT.",
    "progress_signal": "An explicit selected pair π,hπ with h of either forbidden type rejects the parameter. A checked UNSAT proof for both types certifies that all 300·|Y|=25! products tπ are distinct. The normalization rule and its surviving (r,k) would then specify the counterexample without listing Y."
  }
]
