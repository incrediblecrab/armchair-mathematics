{
  "action": "deepen",
  "reason": "The leading candidate B={0,2,15,21} is not a counterexample: an explicit four-dimensional binary code proves α(B)=2^31. The same construction gives a finite search for the other 26 unflagged four-point classes at n=35.",
  "hypothesis": {
    "idea": "Use columns v_i=ω^(i mod 5) z_(i mod 7) in F16, where a^4=a+1, ω=a^3, and each z_j is nonzero. Translation by a multiple of 7 scales all columns by the same nonzero element, so only seven basis tests are needed per pattern.",
    "why": "For B={0,2,15,21}, take z_j=a^(5e_j) with e=(0,1,2,1,2,0,2). Divide the columns on B+t by v_t and order them by offsets (0,21,15,2). In binary coordinates (1,a,a²,a³), encoded low bit first, they are (1,8,p,q) with p in {6,7} and q in {2,12}. Since 6 and 7 differ by 1, both give the same span with 1 and 8; it contains neither 2 nor 12. Thus every translate is a basis. Two distinct family members in one row-code coset could not agree on any translate of B, so each coset contributes at most one member. The star attains the resulting bound.",
    "compute": "For each remaining class normalize z_0=1 and search the 15^6 assignments, pruning whenever assigned columns in a translate are dependent. Retain the seven field elements as a replayable certificate. For any survivor, test unrestricted binary columns before treating it as a counterexample candidate: failure of the scalar construction alone gives no surplus."
  }
}
