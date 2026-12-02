[
  {
    "idea": "Test mixed 5-adic resonances at genus 21: take i copies of τ₂, 10−2i copies of τ₇, and i copies of τ₁₂, for i=1,…,5.",
    "why": "Genus 21 is the first genus beyond Liu–Xu's reported checks. Each tuple has ten marks and total degree 70, as required. All three odd double factorials 5!!, 15!!, 25!! contain a factor of 5, but 25!! also contains 25. The conjectured exponent is 10; the Minkowski bound allows 12.",
    "compute": "For each integral I, use memoized DVV on sorted tuples, scaled as C=24^g g!·∏(2a_j+1)!!·I. In this normalization the merge coefficient is 2a_j+1 and the only possible division in the recursion is by 2, so computation modulo a power of 5 is exact. The scaling factor has 5-adic valuation 24+i. Compute C modulo 5^(14+i), starting with i=3.",
    "progress_signal": "A nonzero residue gives the explicit denominator exponent 24+i−ν₅(C)>10 for that tuple. Five zero residues rule out this family, not the genus."
  },
  {
    "idea": "Test a diagonal integral at the first factorial jump for each p=7,11,13: set g=p(p−1)/2+1 and take p copies of τ_d, where d=1+3(p−1)/2.",
    "why": "Here the prediction is p and the upper bound is p+1. Cyclic rotation of the p marks fixes only the diagonal degree tuple: every other tuple has orbit size p. This makes it possible to isolate one admissible integral without enumerating the tuples.",
    "compute": "Compute S=F_g(1,…,1) for the p-point function by the Liu–Xu normalized n-point recursion over exact rationals. With all arguments equal, a split of m marks depends only on its size j and has multiplicity binom(m,j); the table is indexed only by genus and mark count. Undo the exponential normalization before taking the genus-g coefficient. Reduce p^(p+1)·S modulo p.",
    "progress_signal": "Every scaled coefficient is p-integral by the Minkowski bound, so the residue equals p^(p+1)·⟨τ_d^p⟩_g modulo p. A nonzero residue certifies denominator exponent exactly p+1; zero rules out that diagonal tuple. The first test is ⟨τ₁₀⁷⟩₂₂."
  },
  {
    "idea": "Look for a deficit rather than an excess at (g,p)=(24,17), where the predicted exponent first rises from 2 to 3.",
    "why": "The Minkowski upper bound is exactly 3. Thus the question is whether any admissible tuple survives after multiplication by 17³ and reduction modulo 17. At this genus the DVV recursion eliminates most of the work needed for an exhaustive certificate.",
    "compute": "Index all tuples by partitions of 69 into parts a_i−1. First compute the residues for tuples with every a_i≥8 by scaled DVV; these have at most nine marks. For the rest, pivot on an a_i<8, so (2a_i+1)!! is a unit modulo 17. Fill in increasing mark count: merges are already known, the genus-23 term vanishes after scaling, and only genus 8+16 splits can survive. Indeed, the lower-genus bounds are floor(h/8), and a genus-zero side is dimensionally impossible. Cache the scaled genus-8 and genus-16 residues and group splits by multiplicity.",
    "progress_signal": "One nonzero residue proves equality for this pair and ends the run. Only an all-zero table over every partition certifies a counterexample: it gives ν₁₇(D₂₄)≤2, strictly below 3."
  }
]
