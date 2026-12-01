{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "Abstract (unnumbered): “Fuglede’s conjecture in a finite abelian group says that a nonempty subset tiles by translation if and only if it is spectral, meaning that the space of complex-valued functions on the subset has an orthogonal basis consisting of restrictions of group characters.” §1 (unnumbered): “If E is a nonempty subset of this group, we say that E tiles if there is a subset T for which every group element has exactly one representation e + t, with e ∈ E and t ∈ T.”",
  "reason": "The six unit vectors form a nonempty subset of the finite abelian group (ℤ/3ℤ)⁶, and evaluating each character on them reads off its frequency coordinates as exponents. For example, 001122 − 010212 = 021210 modulo 3; all 15 pairwise row differences contain each residue twice, so every off-diagonal inner product is 2(1+ω+ω²)=0 for ω=exp(2πi/3), and the six nonzero orthogonal restrictions form a basis. The dimension-five control has the same exponent matrix, and neither set tiles: 6 divides neither 729 nor 243. Dropping the first coordinate identifies the unit vectors’ affine span with (ℤ/3ℤ)⁵ and sends the set to Tao’s six-point simplex {0,e₁,…,e₅} [24]; §1 also credits Aten et al. [1] with “counterexamples in dimension five for every odd prime”. This refutes the quoted general conjecture, not Theorem 1.1 (“Let d = 7 or d = 8, and let E be a nonempty subset of ℤ₂ᵈ”) or Question 8.1 (“Does every spectral subset of ℤ₂⁹ with 64 elements tile?”).",
  "check_next": "For a direct certificate check, count residues in the 15 row differences. For the historical match, compare the 6×6 exponent matrix with Tao [24] up to relabeling points and frequencies."
}
