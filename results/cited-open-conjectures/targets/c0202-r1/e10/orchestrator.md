{
  "action": "deepen",
  "reason": "At n=39, the first length still lacking a complete check, a failure of displayed adjacency has an exact SAT formulation that does not require guessing the successor or bounding the rank gap.",
  "hypothesis": {
    "idea": "Search for nonconstant minimum ranks a<b with a nonexempt, such that no one-bit flip of g(a) is a first occurrence with rank in (a,b].",
    "why": "The true successor of a lies in (a,b], so any witness forces a failure. Conversely, every nonexempt displayed failure gives a witness by taking b to be the successor. Thus verified UNSAT settles every internal gap at length 39, not just span four.",
    "compute": "Encode minimality of a and b against all rotations. At length 39, exclude precisely odd-weight sources fixed by rotation through 3 or 13: these are the nonconstant odd-root powers. For each k=1,…,39 set f=a XOR (2^k−1), the rank obtained by flipping one Gray bit. If a<f≤b, require a rotation of g(f) with rank below f. Split by the highest differing bit of a and b and retain checkable UNSAT proofs. For a SAT witness, fix a and minimize b exactly; report both words and ranks, certify the open gap is empty, and compute every relative rotational distance to distinguish a displayed failure from a graph failure."
  }
}
