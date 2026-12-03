{
  "action": "deepen",
  "reason": "A simultaneous binary basis forces at most one family member per code coset. Allowing two or four per coset can certify the same sharp bound under a weaker condition, closing a class for every minimum mask size at once.",
  "hypothesis": {
    "idea": "For unresolved B at n=31, seek a binary matrix M of full row rank b+s, where b=|B| and s is 1 or 2. For each shift t compute K_t={u:(uM)|_{B+t}=0}, and put D=(⋃_t K_t)∖{0}. Test whether the graph on D joining x,y when x+y∈D has no clique of size 2^s.",
    "why": "Within a coset of the row code, two distinct family members agree on a translate of B, so their coefficient difference lies in D. Taking one member as origin makes all remaining members a clique in the graph on D. The proposed test therefore bounds each coset by 2^s members and the whole family by 2^s·2^(31−b−s)=2^(31−b), exactly the star size.",
    "compute": "Try cyclic row codes first where dimension permits, then noncyclic matrices. Reject a matrix if any window has rank below b: its kernel alone violates the test. For s=1, check at most 31 kernel vectors for a pair whose sum lies in D. For s=2, test at most 93 vertices for a 4-clique. Retain M as a reproducible certificate for each success; a failed matrix is not evidence of a counterexample."
  }
}
