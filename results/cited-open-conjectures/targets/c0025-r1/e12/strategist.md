[
  {
    "idea": "Test Sp₆(4) on the 16,320 cosets of its exceptional subgroup G₂(4).",
    "why": "G₂(4) contains elements from both order-63 and order-65 torus families but misses 17. The Sylow 17 subgroup of Sp₆(4) has order 17 and its normalizer acts on it with order 4, so elements of order divisible by 17 contribute exactly 4/17. That leaves only 213/5525 of additional missed mass before the proposed bound is reached.",
    "compute": "Use the 8-dimensional spin module of Spin₇(4) ≅ Sp₆(4). Its vectors of quadratic norm 1 form one orbit with stabilizer G₂(4). For each classical conjugacy-class representative g, compute K = ker(g−I) on the spin module. It is a derangement exactly when the quadratic form vanishes identically on K: otherwise a fixed vector scales to norm 1. Test this using the form on a basis and its polar form on basis pairs; sum the exact sizes of the missed classes.",
    "progress_signal": "The missed classes of order divisible by 17 must recover 4/17. A complete list of the remaining missed classes with mass strictly below 213/5525 certifies a counterexample; a partial list reaching that amount excludes this action."
  },
  {
    "idea": "Test PSUₙ(2) on totally isotropic lines for 4 ≤ n ≤ 36, starting with n = 6, 9, 12.",
    "why": "Every nonzero scalar in F₄ has norm 1. An isometry fixes an isotropic line exactly when some linear factor of its characteristic polynomial has multiplicity at least two. A nontrivial Jordan block yields an isotropic eigenvector; a repeated semisimple eigenvalue gives a Hermitian eigenspace of dimension at least two. A simple linear factor instead gives a nonsingular line. Thus the PSL eigenline calculation does not settle this action.",
    "compute": "Work modulo t³⁷ in the rational group ring of F₄×, writing [a] for determinant a. Start with the unrestricted unitary mass series 1 + t/(1−t)·(Σₐ[a])/3. For each λ in F₄×, replace its full primary factor Aλ = Σₘ 2^(m(m−1))·tᵐ[λᵐ]/|Uₘ(2)| by 1+t[λ]/3: divide by Aλ and multiply by the replacement. The numerator in Aλ counts unipotents. Three times the determinant-1 coefficient in degree n is the exact derangement proportion; quotienting by the center does not change it.",
    "progress_signal": "Report the smallest rational coefficient after normalization and its n. A value below 89/325 gives an explicit action and a reproducible coefficient certificate; otherwise the minimum excludes the entire tested interval, not larger ranks."
  },
  {
    "idea": "Test Co₁ on the 8,292,375 coordinate frames of the Leech lattice, with stabilizer H = 2¹¹:M₂₄.",
    "why": "A fixed frame need not have a fixed coordinate: an element may permute the 24 coordinate pairs and change signs by a Golay codeword. H contains full Sylow 11 and 23 subgroups and has every prime divisor of |Co₁| except 13. The earlier Co₁/Co₃ calculation gives no bound for this stabilizer.",
    "compute": "Use the GAP character tables for H and Co₁. For the embedded subgroup's class fusion, mark each distinct target column once and sum 1/|C_Co₁(g)| over unmarked columns. If fusion is ambiguous, do not pool images from different maps. Resolve any mass-changing ambiguity on the 24-dimensional module Λ/2Λ: mark the orbit of the residue of a norm-8 coordinate vector, then test whether each disputed representative's fixed space meets that orbit. Its residues correspond one-to-one to frames.",
    "progress_signal": "A certificate is the missed Co₁ column list with centralizer orders and exact sum below 89/325. Conversely, certified missed columns already summing to at least 89/325 suffice to stop without resolving the rest."
  }
]
