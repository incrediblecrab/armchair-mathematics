{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "Abstract (unnumbered): “Fuglede’s conjecture in a finite abelian group says that a nonempty subset tiles by translation if and only if it is spectral, meaning that the space of complex-valued functions on the subset has an orthogonal basis consisting of restrictions of group characters.” §1 (unnumbered): “If E is a nonempty subset of this group, we say that E tiles if there is a subset T for which every group element has exactly one representation e + t, with e ∈ E and t ∈ T.”",
  "reason": "The six distinct unit vectors form a nonempty subset of the finite abelian group Z₃⁶, and evaluating a frequency on those vectors reads off its six coordinates. Every difference of distinct frequency rows contains each residue twice (for example, 001122 − 010212 = 021210 modulo 3), so all pairwise inner products equal 2(1+ω+ω²)=0 for ω=exp(2πi/3), and the six characters form a basis. Neither set can tile: 6 divides neither 3⁶=729 nor 3⁵=243. This refutes the abstract’s unrestricted equivalence, not Theorem 1.1 (“Let d = 7 or d = 8, and let E be a nonempty subset of Z₂ᵈ”) or Question 8.1 (“Does every spectral subset of Z₂⁹ with 64 elements tile?”). The six-unit-vector set is Tao’s finite-group example; §1 says, “Tao [24] disproved the conjecture in dimensions five and higher using constructions in finite groups.” §1 also records that Aten et al. [1] “obtained counterexamples in dimension five for every odd prime”.",
  "check_next": "For exact provenance, compare the phase matrix with Tao [24] up to row and column relabeling. The five-dimensional control can be checked directly: deleting the first coordinate on the affine hyperplane ∑xᵢ=1 sends the unit vectors to the control spectrum, and deleting the initial zero of each frequency gives the control points, so the control character matrix is the transpose of the main one."
}
