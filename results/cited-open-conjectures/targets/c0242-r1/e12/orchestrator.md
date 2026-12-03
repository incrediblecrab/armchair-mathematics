{
  "action": "deepen",
  "reason": "Test the six unrestricted rows 8256–8261. Using both 4129 and 4127 on the last four rows reduces the join at 4111 to the same 16+16 split on all six, without assuming constant ends or reflection symmetry.",
  "hypothesis": {
    "idea": "For each surviving end assignment, determine the central block [4127,n−4127] before joining at 4111.",
    "why": "At n=8256–8257, order 8254=2·4127 ties each central bit in that block to its two end bits. At n=8258–8261, order 8258=2·4129 does the same on [4129,n−4129], leaving just four bits of the larger block unassigned. Once the larger block is assigned, [4111,n−4111] extends it by exactly 16 bits on each side.",
    "compute": "Normalize F(0)=0 and run the end sieve. On the last four rows, enumerate the 16 completions of the larger block per surviving assignment and filter by all four W_s mod 4127 using m=n−3=2·4127+r, 1≤r≤4. Join the two 16-bit flanks on all four residues mod 4111, retaining every match with its originating assignment. Continue with fewest-free-bit prime joins. Apply exact closure to branches constant on [3137,N−3137]; prune other branches separately. Certify any surviving nonconstant profile by computing W_0 through W_3 over the integers."
  }
}
