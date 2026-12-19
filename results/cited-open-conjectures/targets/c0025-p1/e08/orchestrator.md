{
  "action": "deepen",
  "reason": "Only two parameters have been tested for PSU_n(q) on nonsingular lines. One exact generating function can test the whole family without class-fusion tables, including the cases where conditioning on determinant one matters most.",
  "hypothesis": {
    "idea": "Search the nonsingular-line actions of simple PSU_n(q), prioritizing small q and ranks divisible by q+1. Test the SU proportion directly rather than using the U proportion as a proxy.",
    "why": "A unitary element fixes a nonsingular line exactly when some norm-one eigenvalue has a size-one Jordan block. Thus only q+1 primary factors need modification in the unitary cycle index. The projective center fixes every line, so the resulting SU proportion is exactly the requested delta.",
    "compute": "Let L(z)=sum over partitions lambda of z^|lambda|/c_U(lambda,q), with c_U the unipotent centralizer order, and let B(z) restrict that sum to partitions having no part 1. For each character chi of D=mu_(q+1), form F_chi(z) times the product over a in D of B(chi(a)z)/L(chi(a)z), where F_chi=1/(1-z) for trivial chi and 1 otherwise. Sum the degree-n coefficients over chi, without dividing by q+1: this conditions on determinant one. Reproduce the two logged values first, then scan prime powers q<=32 and ranks 2 through 60 with simple PSU_n(q), comparing exact coefficients with 89/325. If a violation appears, verify it independently by a full SU class sum; otherwise use coefficient bounds on a circle of radius between 1 and q to control the untested ranks for the closest field sizes."
  }
}
