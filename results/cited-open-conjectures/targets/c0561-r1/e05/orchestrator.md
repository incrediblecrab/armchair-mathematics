{
  "action": "deepen",
  "reason": "There is a way to rule out (12,5) without symmetry assumptions or enumeration. More generally, a counterexample appears to need members on at least two distinct ranks strictly between d and n−d. This would move the first unresolved d=5 search to (13,5), where both ranks 6 and 7 would be compulsory.",
  "hypothesis": {
    "idea": "Prove the single-interior-rank bound by extending the occupied members of that rank to a common basis for two inclusion matrices.",
    "why": "Let M be the members on the sole interior rank k. Their columns in the d-subset versus k-subset inclusion matrix are independent: a nonzero dependence also sums to zero over supersets of every set of size below d, by double counting. On any (d+1)-subset S of a nonzero column, some trace is missing. Inclusion–exclusion for that missing trace forces the sum over supersets of S to vanish too. Induct on |S|, since every larger S also has a missing trace. At size k this contradicts the nonzero coefficient.",
    "compute": "Work over the rationals. Extend M to a column basis K of size binom(n,d), using full row rank of the inclusion matrix. Show that the upper inclusion matrix, with rows indexed by (n−d)-sets and the same k-set columns, has the same row space: its rows test disjointness from a d-set, so inclusion–exclusion gives one containment, and equal rank gives equality. The two nonsingular minors on K then give perfect containment matchings from rank d to K and from K to rank n−d. Join them and extend through the outer ranks by ordinary rank matchings. Verify that these binom(n,d) chains cover every possible member of the family. For (12,5), k=6 is the only interior rank, so this certificate would settle the entire case."
  }
}
