{
  "action": "deepen",
  "reason": "A nonexempt span-four pair would refute both conjectures: the low rank bit is the Gray word’s weight parity, so ranks a and a+4 have equal weight parity and no relative rotation can have distance one. The existing span-four exclusion fixes the prefix weight at six.",
  "hypothesis": {
    "idea": "Search for a span-four pair symbolically, leaving the entire prefix and the trie split depth unrestricted. Start at the unchecked composite lengths 39 and 40, then test 47, 53, and 59.",
    "why": "Only one interior rank needs a lowering witness. Nonconstant first occurrences end in 1, so their ranks are 1 or 2 modulo 4. For a ≡ 1 the only possible interior minimum is a+1; for a ≡ 2 it is a+3.",
    "compute": "Encode nonconstant endpoints a and a+4 without overflow. For rank bits y₁…yₙ set y₀=0 and yₙ₊ⱼ=yₙ XOR yⱼ; the rank bits after rotation by s are yₛ XOR yₛ₊ⱼ for j=1,…,n. Require both endpoints to be minimal over all rotations and one rotation to strictly lower the sole eligible interior rank. First recover 14→18 at n=6 with exemptions disabled. Then exclude predecessors that repeat an odd-weight root. For any hit, independently report both words and ranks, their minimum rotation ranks, the lowering rotation for the interior candidate, and the predecessor’s least period and root weight."
  }
}
