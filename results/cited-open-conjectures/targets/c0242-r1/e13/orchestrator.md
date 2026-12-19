{
  "action": "deepen",
  "reason": "Rows 8266 and 8267 are the only gaps in 8230–8275. Both admit an unrestricted search with just six free bits in the first central join and a 16+16 split in the largest planned join.",
  "hypothesis": {
    "idea": "Test whether either row admits a nonconstant profile of deficit at least four, without assuming reflection symmetry or constant ends.",
    "why": "For every valid shift s, the six allowed words at order 8264=8·1033 imply F(4132+s)=F(s). This fixes three central bits at n=8266 and four at n=8267. The prime-4129 central windows have lengths nine and ten, respectively, leaving six free bits on either row. Order 8266=2·4133 supplies an independent triple-equality check.",
    "compute": "Normalize F(0)=0 and sieve end assignments through 8147, enforcing both spaced-word constraints. For each surviving assignment, test all 64 central completions at 4129, then all 16 flank extensions per survivor at 4127. At 4111 match the two 16-bit flanks on all four W_s residues. Retain every match with its originating assignment and continue with the fewest-free-bit prime joins. At 3137, a constant block [3137,n−3137] permits exact closure since B(N,3136)≤B(8255,3136)<1 on both odd prefixes. Test every other branch separately. For any surviving nonconstant profile, report its support and compute M_0 through M_3 over the integers; modular zeros alone do not certify it."
  }
}
