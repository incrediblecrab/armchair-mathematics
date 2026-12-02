{
  "action": "deepen",
  "reason": "Test duals of dense rank-four geometries. This reaches high degree without enumerating the dual flats. Unlike adding parallel copies to the tested matroid, adding them before dualizing changes both its rank and its lattice of flats.",
  "hypothesis": {
    "idea": "Take N = PG(3,q) with multiplicities a and b on two skew lines and multiplicity one elsewhere; test M = N*. Start with q = 2,3 and 1 ≤ a ≤ b subject to |E| ≤ 90. The case a = b = 1 gives the unmodified baseline.",
    "why": "The dual has rank |E|−4. Unequal multiplicities create long series classes on selected supports while retaining the incidences of the projective core. A collision of interior gamma roots in these high degrees would not be detected by the rank-six discriminant searches.",
    "compute": "Lift the kernel calculation to the Boolean subset poset: on [A,B] use the characteristic polynomial of (M|B)/A. This preserves the top-column inversion because for nonflat A and flat B containing A that minor has a loop, so its characteristic polynomial vanishes; descending induction eliminates all nonflat cuts. Now transpose by complementation. For C⊆D in N put p=|D|−|C|−rk_N(D)+rk_N(C), the corresponding dual rank increment. Set Z_CD=(−x)^p and T_CD=(−1)^p(1+x+⋯+x^p). The desired entry is (Z T⁻¹)_{∅,E}; transposition reverses the factor order. Compress by (i,F)=(|C|,cl_N C): the number of supersets D adding j elements with closure G≥F is Σ_{F≤U≤G} μ(U,G) binom(|U|−i,j), where |U| counts copies. Thus only primal flats are needed. Compute integer gamma polynomials and compare the degree of their square-free part with its exact Sturm count on (−∞,0). For any deficit, report q,a,b, the polynomial, and the endpoint variations."
  }
}
