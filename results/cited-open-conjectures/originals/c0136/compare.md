{
  "found": true,
  "label": "Conjecture 2.5 (iii)",
  "original_statement": "Conjecture 2.5. Let \\(p\\) be a prime number and \\(g\\ge 2\\). Let \\(\\operatorname{ord}(p,n)\\) denote the maximum integer such that \\(p^{\\operatorname{ord}(p,n)}\\mid n\\), then\ni) \\(\\operatorname{ord}(2,D_g)=3g+\\operatorname{ord}(2,g!)\\),\nii) \\(\\operatorname{ord}(3,D_g)=g+\\operatorname{ord}(3,g!)\\),\niii) \\(\\operatorname{ord}(p,D_g)=\\lfloor\\frac{2g}{p-1}\\rfloor\\) for \\(p\\ge 5\\), where \\(\\lfloor x\\rfloor\\) denotes the maximum integer that is not larger than \\(x\\).",
  "hypotheses": [
    "Denote by \\(\\overline{\\mathcal M}_{g,n}\\) the moduli space of stable \\(n\\)-pointed genus \\(g\\) complex algebraic curves.",
    "We have the morphism that forgets the last marked point \\(\\pi:\\overline{\\mathcal M}_{g,n+1}\\longrightarrow\\overline{\\mathcal M}_{g,n}\\). Denote by \\(\\sigma_1,\\ldots,\\sigma_n\\) the canonical sections of \\(\\pi\\), and by \\(D_1,\\ldots,D_n\\) the corresponding divisors in \\(\\overline{\\mathcal M}_{g,n+1}\\). Let \\(\\omega_\\pi\\) be the relative dualizing sheaf, we have the following tautological classes on moduli spaces of curves. \\(\\psi_i=c_1(\\sigma_i^*(\\omega_\\pi))\\)",
    "Hodge integrals are intersection numbers of the form \\(\\langle\\tau_{d_1}\\cdots\\tau_{d_n}\\kappa_{a_1}\\cdots\\kappa_{a_m}\\mid\\lambda_1^{k_1}\\cdots\\lambda_g^{k_g}\\rangle:=\\int_{\\overline{\\mathcal M}_{g,n}}\\psi_1^{d_1}\\cdots\\psi_n^{d_n}\\kappa_{a_1}\\cdots\\kappa_{a_m}\\lambda_1^{k_1}\\cdots\\lambda_g^{k_g}\\), which are rational numbers because the moduli space of curves are orbifolds. They are nonzero only when \\(\\sum_{i=1}^n d_i+\\sum_{i=1}^m a_i+\\sum_{i=1}^g ik_i=3g-3+n\\).",
    "Let \\(\\operatorname{denom}(r)\\) denote the denominator of a rational number \\(r\\) in reduced form (coprime numerator and denominator, positive denominator).",
    "For \\(2g-2+n\\ge 1\\), we define \\(D_{g,n}=\\operatorname{lcm}\\left\\{\\operatorname{denom}\\left(\\int_{\\overline{\\mathcal M}_{g,n}}\\psi_1^{d_1}\\cdots\\psi_n^{d_n}\\right)\\;\\middle|\\;\\sum_{i=1}^n d_i=3g-3+n\\right\\}\\), and for \\(g\\ge 2\\), \\(D_g=\\operatorname{lcm}\\left\\{\\operatorname{denom}\\left(\\int_{\\overline{\\mathcal M}_{g,n}}\\psi_1^{d_1}\\cdots\\psi_n^{d_n}\\right)\\;\\middle|\\;\\sum_{i=1}^n d_i=3g-3+n,\\ d_i\\ge 2,\\ n\\ge 1\\right\\}\\),",
    "where lcm denotes the least common multiple.",
    "A node on a curve is a point that is locally analytically isomorphic to a neighborhood of the orgin of \\(xy=0\\) in the complex plane \\(\\mathbb C^2\\).",
    "If \\(\\Sigma\\) is a nodal curve, define its normalization \\(\\tilde\\Sigma\\) to be the Riemann surface obtained by “ungluing” its nodes. Let \\(p:\\tilde\\Sigma\\to\\Sigma\\) denote the canonical normalization map. The preimages in \\(\\tilde\\Sigma\\) of the nodes of \\(\\Sigma\\) are called node-branches.",
    "A stable curve is a connected and compact nodal curve, which means that its singular points are nodes and satisfy the stability conditions: (i) each genus 0 component has at least three node-branches; (ii) each genus 1 component has at least one node-branch."
  ],
  "differences": [
    {
      "what": "(A) leaves out the explicit condition \\(\\sum_i a_i=3g-3+n\\) in the definition of \\(D_g\\).",
      "matters": false,
      "why": "Only top-degree products contribute. If integration is defined only in top degree, the condition is implicit; under the zero convention, every other product contributes denominator 1. Since \\(a_i\\ge 2\\), top degree also forces \\(1\\le n\\le 3g-3\\). The least common multiple is unchanged."
    },
    {
      "what": "(A) calls the moduli object a Deligne–Mumford stack and does not explicitly say “complex”; (B) calls it a moduli space of complex curves and uses its orbifold intersection numbers.",
      "matters": false,
      "why": "These are the same stack intersection numbers, not degrees on the coarse moduli space. Both use the full moduli of connected stable pointed curves, with no smoothness or genericity restriction. The node-branch stability conditions quoted from §3 describe unpointed curves; for pointed stability the markings also count."
    },
    {
      "what": "(A) writes \\(a_i\\) for \\(d_i\\) and \\(c_1(L_i)\\) for \\(c_1(\\sigma_i^*\\omega_\\pi)\\).",
      "matters": false,
      "why": "The pullback of the relative dualizing sheaf along the marked section is the cotangent line at that marking. Both definitions use only powers of these same classes, with integer exponents at least 2; no Hodge or kappa class enters either least common multiple."
    },
    {
      "what": "(A) uses a valuation on all rationals, including a convention at zero; (B) uses the maximum divisibility exponent. (B) also spells out the meanings of floor and lcm.",
      "matters": false,
      "why": "Both use positive reduced denominators, so \\(D_g\\) is a positive integer and \\(\\nu_p(D_g)=\\operatorname{ord}(p,D_g)\\). The floor and least common multiple have the same meanings in both."
    },
    {
      "what": "(A) explicitly calls \\(g\\) an integer and puts primality in clause (iii); (B) states primality in the preamble and takes \\(g\\) to be the genus.",
      "matters": false,
      "why": "Both quantify over every integer \\(g\\ge 2\\) and every prime \\(p\\ge 5\\). The computations through \\(g=20\\) reported before the original conjecture are evidence, not a hypothesis."
    },
    {
      "what": "The supplied excerpt is numbered 1.2, attributes the conjecture to Liu–Xu, and gives only clause (iii) of their Conjecture 2.5.",
      "matters": false,
      "why": "Clauses (i) and (ii) are separate assertions about 2 and 3, not assumptions for (iii). A counterexample to (A) would refute the original clause (iii), and hence the full conjecture."
    }
  ],
  "corrected_statement": ""
}
