{
  "action": "team",
  "reason": "The equality case suggests testing other exceptional groups in characteristic two on building vertices. Three untested sets of parabolic actions admit exact counts from root data alone, without relying on the unavailable GAP tables.",
  "hypothesis": {
    "idea": "Test both parabolic actions of ³D₄(2), of degrees 819 and 2457; all maximal parabolics of F₄(2); and all maximal rational parabolics of ²E₆(2).",
    "why": "In the simply connected cover, write g=su. If s fixes a rational parabolic of the specified type, its connected centralizer has a rational flag orbit of odd size through that parabolic. The 2-element u fixes a point of this orbit. Thus g deranges exactly when s does. Passing to the simple central quotient preserves the proportion.",
    "compute": "For each group, enumerate semisimple torus representatives t satisfying wF(t)=t, deduplicating by Weyl orbit. For parabolic type I, t deranges exactly when wF fixes no double coset in W_t\\W/W_I, where W_t is the Weyl stabilizer of t. With C the finite centralizer, sum |G:C|·|C|₂² over deranging representatives to get D. Check that the unrestricted sum is |G|, then compare 325D with 89|G|. For any strict failure, retain I and the omitted-class contributions as the certificate."
  }
}
