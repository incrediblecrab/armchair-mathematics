{
  "action": "deepen",
  "reason": "Finish the unrestricted binary cube in C₉⁴. Here D=33 and k₀=4, so a capacity vector of total 68 with no 36-term zero sum would refute the conjecture at its first predicted equality. The extreme-point checks leave interior vectors unresolved.",
  "hypothesis": {
    "idea": "An interior capacity vector may avoid all 36-term zero sums. Test the entire family by projecting away one coordinate and excluding all lifts of each projected witness at once.",
    "why": "Write vertices as (u,b), with u in {0,1}³. Fix projected counts x_u totaling 36 with Σx_u u=0 mod 9. If x_u≤c_{u,0}+c_{u,1} for every u, the attainable fourth-coordinate sums are every integer from A=Σmax(0,x_u−c_{u,0}) to B=Σmin(x_u,c_{u,1}). Thus x lifts to a zero sum exactly when [A,B] contains a multiple of 9.",
    "compute": "Search integer capacities 0≤c≤8 of total 68. For each candidate, solve exactly for a liftable x. When one exists, exclude every capacity vector satisfying its lift criterion, including cube-symmetric images, rather than excluding just one lift. If no x exists, report the 16 capacities and independently compute the indexed coefficient [z³⁶e₀]∏ᵥ(1+zeᵥ)^{cᵥ}. If the capacity search is exhausted, rule out this cube family only."
  }
}
