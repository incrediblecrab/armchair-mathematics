[
  {
    "idea": "Test the first factorial jump: (g,p)=(21,7) and (55,11), with p identical insertions and one exceptional insertion. Start with ⟨τ₉⁷τ₅⟩₂₁ and ⟨τ₁₅¹¹τ₉⟩₅₅.",
    "why": "Here 2g=p(p−1), so Liu–Xu predicts p while the Minkowski upper bound is p+1. Taking n=p+1 also makes the recursion factor 2g+n−1 exactly p².",
    "compute": "Compute F_g(1,…,1,x) with p ones by Proposition 2.4 of the second paper, grouping splits by the number of ones on each side. For each a,b≥2 satisfying pb+a=3g+p−2, extract [x^a] after multiplying by p^(p+1). Modulo p this coefficient equals p^(p+1)⟨τ_b^p τ_a⟩_g: cyclic permutation of the first p marks groups every other contribution into orbits of size p, and the Minkowski bound makes each scaled contribution p-integral.",
    "progress_signal": "A nonzero residue, reported with (g,p,a,b), certifies denominator exponent exactly p+1 for that explicit integral. Zero residues rule out this entire family at the tested pair, not the conjecture."
  },
  {
    "idea": "Test two large insertions at the 125 factor in DVV: ⟨τ₆₂²τ₂^(3g−125)⟩_g for g=49,50,51.",
    "why": "Raising an insertion from 61 to 62 changes its DVV divisor from 123!! to 125!!, adding three factors of 5 at once. Genus 50 is particularly informative: the predicted exponent is 25, but the upper bound is 31. The divisor alone is not evidence; cancellation in the integral is the test.",
    "compute": "Use exact rational arithmetic and Theorem 1.2 of the second paper on ⟨τ₀τ_(a+1)τ_bτ₂^m⟩. String and dilaton reduce the computation to profiles with at most two exceptional exponents. Group splits of the m twos with binomial multiplicities; within each genus process increasing m and, at fixed m and a≥b, decreasing a. The same table gives the neighboring profiles (61,63) and (60,64) without another run.",
    "progress_signal": "Return the tuple and reduced fraction if its denominator exponent exceeds floor(g/2). At g=50, an exponent of 26 already refutes the conjecture; attaining 31 is unnecessary."
  },
  {
    "idea": "Test a failure in the opposite direction: at (g,p)=(24,17), could every pure descendant miss the predicted third factor of 17?",
    "why": "The Minkowski upper bound is exactly 3, so one denominator divisible by 17³ settles equality here. A shortfall requires a certificate covering every profile, but at this genus jump only the genus split 8+16 can contribute at depth three.",
    "compute": "Work with residues of 17³ times each integral. First test profiles with all a_i≥8 by enumerating partitions of 69 into parts a_i−1≥7; these have at most nine marks. For a distinguished 2≤a_i<8, the DVV divisor (2a_i+1)!! is a 17-unit and joins have fewer marks. The genus-23 term vanishes modulo 17 after scaling. Among stable splits, genus-zero factors vanish by dimension, and the Minkowski bounds kill all positive-genus splits except 8+16 and its reverse. Tabulate the surviving split sums from the two lower-genus tables, retaining the multiplicities of labeled splits.",
    "progress_signal": "If the all-large residues and every low-mark split sum vanish, induction on the number of marks certifies ν₁₇(D₂₄)≤2, a counterexample. Stop instead on any explicit denominator divisible by 17³: that proves the conjectured equality at this pair."
  }
]
