{
  "action": "extremes",
  "reason": "Four is the smallest rank gap that can fail. Every nonconstant minimum-rank rotation ends in 1, since it starts at the beginning of a longest zero run. Its rank is therefore 1 or 2 modulo 4. Gaps below four are either 1 or a step from 4j+2 to 4j+5; in both cases the rank XOR is all ones below its highest bit, so the displayed words differ in one bit.",
  "hypothesis": {
    "idea": "Search for a nonexempt consecutive pair at ranks a and a+4. This tests all prefixes at once, including pairs that cross a long binary carry.",
    "why": "The endpoints have the same rank parity, hence the same Gray-word weight parity. No relative rotation can put them at distance one. Only one interior rank can be a first occurrence, so a single lowering rotation certifies consecutiveness.",
    "compute": "Encode both endpoints as nonconstant rotation minima, with a+4 in range. For a ≡ 1 mod 4 require a lowering rotation at a+1; for a ≡ 2 mod 4 require one at a+3. First recover the exempt control 30→34 at n=8, then exclude predecessors that are proper powers of primitive odd-weight roots. Test n=39,40 and then 44–64. For any hit, retain the endpoint ranks and words, all endpoint rotation ranks, the interior lowering shift, and the predecessor's least period and root weight."
  }
}
