[
  {
    "idea": "Eliminate the unknown constant: prove that P is equivalent to the universal natural-number bound b ≤ s² + 2s, where b = blockSensitivity f and s = sensitivity f.",
    "why": "The gadget g(t,x) = t XOR f(x) has sensitivity s+1. For either prescribed output it has a witness with b+1 disjoint sensitive blocks: use a maximizing x and add the singleton selector block. Its k-fold composition on disjoint inputs therefore has block sensitivity at least (b+1)^k and sensitivity at most (s+1)^k. If b > s²+2s, the ratio grows without bound. Conversely, the proposed universal bound gives P with C=3.",
    "compute": "Prove the one-step composition lemmas first. For each outer sensitive block, form its j-th lifted block by taking the union of the j-th inner blocks across its coordinates, choosing inner witnesses with the required output bits.",
    "progress_signal": "A Lean equivalence that makes a single finite truth table with b > s²+2s sufficient to prove answer_notP."
  },
  {
    "idea": "Prove a quadratic bound for disjoint sensitive pairs by a random walk, then test whether the same argument extends to triples.",
    "why": "Normalize the witness to zero and let m be the number of sensitive pairs. Put one random bit in each of k uniformly chosen distinct pairs, complete one uniformly chosen pair, then erase the other k−1 bits in random order. The endpoints have opposite outputs. Viewed backwards, the erasures are uniform additions. Thus each of the 2k−1 addition or erasure steps changes the output with probability at most s/[2(m−k+1)], and the completion step with probability at most s/k.",
    "compute": "The union bound gives 1 ≤ s((2k−1)/(2(m−k+1)) + 1/k). Taking k=2s when 1 ≤ 2s ≤ m yields m ≤ 4s²+s−1. For triples, compute shortest paths on histograms of block weights from all-empty to one-full. Give each transition cost 1/max(d_forward,d_reverse), where d counts available flips per vertex. A uniform edge between the two histogram classes changes the output with probability at most s times this cost; f need not be symmetric.",
    "progress_signal": "A Lean quadratic bound for pair witnesses, and exact rational path costs at m=8,16,32 testing the target cost O(1/√m) for triples."
  },
  {
    "idea": "Build an exact finite SAT test for the existence, in any dimension, of a function with sensitivity ≤ d and block sensitivity ≥ m.",
    "why": "Shrink m disjoint sensitive blocks at a witness x to inclusion-minimal ones. Every coordinate of a resulting block B is sensitive at flip x B, so |B| ≤ d. Freeze all unused coordinates, translate x to zero, normalize its output to zero, and pad each block to width d with ignored coordinates. It now suffices to color one cube of dimension dm: pin zero to 0 and each single full block to 1. Conversely, any such coloring respecting the sensitivity bound supplies the required witness.",
    "compute": "Use a Boolean variable per vertex, an XOR indicator per edge, and an at-most-d constraint on indicators incident to each vertex. Start with d=2 and m=3,4,5: only 64, 256, and 1024 vertex variables. Do not pin proper subsets of padded blocks.",
    "progress_signal": "A SAT model gives an explicit truth table. A Lean-checked UNSAT certificate at even one (d,m), together with the reduction, proves blockSensitivity f < m in every dimension whenever sensitivity f ≤ d."
  }
]
