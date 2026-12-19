{
  "action": "deepen",
  "reason": "The evidence favors real-rootedness: the double-insertion obstruction is not a tree row. The 4,392 unresolved switch rows are worth settling because their passing moment tests use only the first nine coefficients and cannot detect every nonreal pair.",
  "hypothesis": {
    "idea": "A switch row passes the order-eight tests but fails real-rootedness at full degree. Test this directly, starting with the 24 unresolved L=4 rows.",
    "why": "At L=4, at most two coefficients are missing. Even at L=32, the reciprocal reduction has degree at most 80, so there is no need to rely on another necessary test.",
    "compute": "For each unresolved row set m=floor((n-i)/2) and compute c_0 through c_m by exact block insertion, sharing common prefixes. Truncate at combined x,y-degree 2(i+m)+1: substitution never lowers that degree, and the term for c_j has degree 2(i+j)+1. Reconstruct the full row P by reciprocity. Use rational sign intervals for fast positive certification of the reduced polynomial Q; if they do not certify all roots, count the real roots of P/gcd(P,P') by whole-line Sturm. Report a counterexample only with its ordered composition, i, exact P, and a Sturm count strictly below the squarefree degree."
  }
}
