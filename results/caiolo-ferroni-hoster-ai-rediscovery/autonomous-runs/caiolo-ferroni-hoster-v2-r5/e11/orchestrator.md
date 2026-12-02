{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but one flag can encounter several exceptional flats at different ranks. Attaching lines to distinct points of a dependent core tests that interaction. Unlike a parameter sweep, a single nonreal root in a coefficient polynomial would guarantee a finite counterexample.",
  "hypothesis": {
    "idea": "Start with the Fano, non-Fano, Vámos, and Pappus matroids. At each marked point p_i, attach a line with m_i private points by parallel connection along p_i. Vary the line sizes independently, starting with every core point marked.",
    "why": "A flat has type (F,J), where F is its core flat and J records which attached lines contain a private point of the flat. Its rank is rk(F)+|J|. From a fixed flat of this type, the number of extensions of type (F',J') is zero unless F⊆F' and J⊆J'; otherwise it is the product of m_i over i in J'−J with p_i not in F'. Each line enters J only once per flag, so the gamma polynomial G is affine in each m_i separately.",
    "compute": "Use these extension counts in B⁻¹Z. Write z_i=m_i−1 and recover every coefficient A_S(t) of ∏_{i∈S}z_i by finite differences from m_i∈{1,2}. Test each nonzero A_S by exact Sturm counts. Setting z_i=N on S and zero elsewhere gives N^(−|S|)G→A_S, so if A_S has a nonreal root, double integer N until the finite matroid fails and certify its H* directly from the kernel recurrence. If every A_S passes, test for common alternating cuts: with endpoint signs checked, those would exclude all positive line sizes at once."
  }
}
