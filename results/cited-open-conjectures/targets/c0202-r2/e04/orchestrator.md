{
  "action": "deepen",
  "reason": "Search for a skipped necklace rather than guessing consecutive pairs. If a later necklace occurs before every later one-flip neighbor of a primitive predecessor, that predecessor’s true successor must violate adjacency in Q_n.",
  "hypothesis": {
    "idea": "Test whether canonical nonconstant words x,z exist with x primitive, r=rk(x)<t=rk(z), and C(x XOR e_i) outside (r,t] for every i. This condition is necessary and sufficient for a failure with primitive predecessor at a fixed length: for necessity, take z to be the true successor.",
    "why": "The search needs only two unknown words and comparisons over rotations of their one-bit neighbors. It does not need to count necklaces or assume the failing words belong to a chosen family. Requiring x primitive rules out the periodic exception.",
    "compute": "Encode the condition in SAT at n=38,40,41, starting with the two even lengths underrepresented in the log. For each i, require either some rotation of x XOR e_i to rank below r, or every rotation to rank above t; equality to r is impossible because the weight changed. For any witness, binary-search [r+1,t] for the least s with H(s+1)<H(r+1). Report x,g(s), their canonical ranks, the common count H(r+1)=H(s), and the minimum rotation Hamming distance. Distinguish solver timeouts from proved unsatisfiability."
  }
}
