{
  "found": true,
  "label": "Conjecture 4.7. (Stretching Conjecture)",
  "original_statement": "Conjecture 4.7. (Stretching Conjecture) Given highest weights λ, µ, ν of a Lie algebra of type \\(A_r\\), \\(B_r\\), \\(C_r\\), or \\(D_r\\), let\n\\[C^{n\\nu}_{n\\lambda,n\\mu}=\\begin{cases}f_1(n)&\\text{if }n\\equiv 1\\bmod N,\\\\ \\vdots&\\\\ f_N(n)&\\text{if }n\\equiv N\\bmod N\\end{cases}\\]\nbe the quasi-polynomial representation of the stretched Clebsch–Gordan coefficient \\(C^{n\\nu}_{n\\lambda,n\\mu}\\). Then the coefficients of each polynomial \\(f_i\\) are all nonnegative.",
  "hypotheses": [
    "Given highest weights λ, µ, and ν for a finite dimensional complex semisimple Lie algebra, we denote by \\(C^\\nu_{\\lambda\\mu}\\) the multiplicity of the irreducible representation \\(V_\\nu\\) in the tensor product of \\(V_\\lambda\\) and \\(V_\\mu\\); that is, we write\n\\[V_\\lambda\\otimes V_\\mu=\\bigoplus_\\nu C^\\nu_{\\lambda\\mu}V_\\nu.\\tag{1}\\]",
    "In general, the numbers \\(C^\\nu_{\\lambda\\mu}\\) are called Clebsch–Gordan coefficients. In the specific case of type \\(A_r\\) Lie algebras, the values \\(C^\\nu_{\\lambda\\mu}\\) defined in equation (1) are called Littlewood–Richardson coefficients. When we are specifically discussing the type \\(A_r\\) case, we will adhere to convention and write \\(c^\\nu_{\\lambda\\mu}\\) for \\(C^\\nu_{\\lambda\\mu}\\).",
    "Recall that when \\(\\mathfrak g\\) is of type \\(A_r\\), so that \\(\\mathfrak g\\cong\\mathfrak{sl}_{r+1}(\\mathbb C)\\) for some \\(r\\geq 2\\), the highest weights are (with respect to the canonical basis) partitions of length \\(r\\), i.e., sequences λ of integers \\(\\lambda_1\\geq\\cdots\\geq\\lambda_n\\geq 0\\). We write \\(|\\lambda|\\) for \\(\\sum_i\\lambda_i\\), the size of the partition λ.",
    "In the tables that follow, all weights are given in the basis of fundamental weights for the corresponding Lie algebra.",
    "The polyhedral method is also reasonably efficient for type D Lie algebras with rank 4, the lowest rank in which they are defined.",
    "By stretching of multiplicities, we refer to the function \\(e:\\mathbb Z_{>0}\\to\\mathbb Z_{\\geq 0}\\) defined by \\(e(n)=C^{n\\nu}_{n\\lambda,n\\mu}\\).",
    "It follows from the definitions of the BZ-polytopes that, given any highest weights λ, µ, ν of a semisimple Lie algebra, \\(C^{n\\nu}_{n\\lambda,n\\mu}=e(n)\\) is a quasi-polynomial in \\(n\\). Indeed, \\(e(n)\\) is, in polyhedral language, the Ehrhart quasi-polynomial of the corresponding BZ-polytope.",
    "Given a convex polytope \\(P\\), let\n\\[nP=\\{x:(1/n)x\\in P\\},\\qquad n=1,2,\\ldots.\\]\nIf \\(P\\) is a \\(d\\)-dimensional rational polytope in \\(\\mathbb R^k\\), then the counting function \\(i_P(n)=\\#(nP\\cap\\mathbb Z^k)\\) is a quasi-polynomial function of degree \\(d\\); that is, there are polynomials \\(f_1(n),\\ldots,f_N(n)\\) of degree \\(d\\) s.t.\n\\[i_P(n)=\\begin{cases}f_1(n)&\\text{if }n\\equiv 1\\bmod N,\\\\ \\vdots&\\\\ f_N(n)&\\text{if }n\\equiv N\\bmod N.\\end{cases}\\]",
    "If we put \\(P=H^\\nu_{\\lambda\\mu}\\), then the Ehrhart quasi-polynomial of \\(P\\) is just the stretched Littlewood–Richardson coefficient \\(c^{n\\nu}_{n\\lambda,n\\mu}\\)."
  ],
  "differences": [
    {
      "what": "(A) calls this Conjecture 1 ([DM06]); (B) calls it Conjecture 4.7 and credits the earlier type-A case to King, Tollu, and Toumazet.",
      "matters": false,
      "why": "The numbering and attribution do not change the assertion; both statements include all four listed types."
    },
    {
      "what": "(A) writes \\(c^\\mu_{\\lambda,\\nu}\\) in every type. (B) writes \\(C^\\nu_{\\lambda\\mu}\\), using lowercase \\(c\\) specifically for type A.",
      "matters": false,
      "why": "For a counterexample with weights (λ, µ, ν) in (A), take (λ, ν, µ) in (B). The two tensor factors and the target representation then agree at every stretch. No symmetry exchanging a factor with the target is needed."
    },
    {
      "what": "(A) defines dominant integral weights using fundamental weights; (B) says “highest weights,” describes type-A weights in partition coordinates, and uses fundamental-weight coordinates in its B, C, and D tables.",
      "matters": false,
      "why": "The highest weights of the finite-dimensional irreducibles are exactly the dominant integral weights. The coordinate conventions do not restrict the triples in Conjecture 4.7. In particular, the partition-size matching used in the type-A hive computations is not stated as a hypothesis on the abstract weights in (1) or 4.7. Neither conjecture requires generic weights, a root-lattice condition, nonzero multiplicity at stretch one, or a choice of Lie group."
    },
    {
      "what": "(A) uses \\(n\\) for rank and \\(t\\) for stretch; (B) uses \\(r\\) and \\(n\\), respectively. (A) gives no separate rank conventions; (B)’s type-A partition discussion says \\(r\\geq2\\), and its type-D discussion identifies 4 as the lowest rank.",
      "matters": false,
      "why": "Neither conjecture imposes the fixed-rank hypothesis of (B)’s algorithmic theorem or an upper rank bound. The usual simple type D starts at rank 4. Even if the earlier type-A convention is read as excluding A₁, it cannot shelter a counterexample: by the rank-one Clebsch–Gordan rule the triangle inequalities are unchanged by stretching, and only parity can vary. Every constituent is therefore constant 0 or 1."
    },
    {
      "what": "(A)’s general definition allows complex-valued quasipolynomials of unspecified degree. (B) defines the particular stretching function as nonnegative-integer-valued and explains its quasipolynomiality by rational-polytope lattice-point counting, using hives in type A.",
      "matters": false,
      "why": "Both concern the same multiplicity function on all positive integer stretches, not arbitrary quasipolynomials or arbitrary rational polytopes. The Ehrhart degree description is not an extra hypothesis on the weights."
    },
    {
      "what": "(A) says “all coefficients of the quasipolynomial” and calls its quasi-period \\(p\\); (B) displays the constituents modulo \\(N\\) and says “the coefficients of each polynomial \\(f_i\\) are all nonnegative.”",
      "matters": false,
      "why": "Under (A)’s Definition 1.4 these are the same coefficients: the ordinary monomial coefficients of each residue-class polynomial in the stretch variable itself, including its constant term. Neither statement requires strict positivity or a minimal period. Passing to a common multiple of two periods only repeats constituents, since polynomials agreeing on an infinite residue class are identical. A negative coefficient in (A) therefore refutes (B)."
    }
  ],
  "corrected_statement": ""
}
