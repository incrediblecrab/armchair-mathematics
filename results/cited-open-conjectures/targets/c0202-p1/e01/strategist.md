[
  {
    "idea": "Break the period of a known composite counterexample by one bit and test whether the failure survives at prime length.",
    "why": "The paper reports nonadjacent pairs at lengths 9 and 15. Repeating the predecessor preserves its competing rotations; one insertion or deletion breaks exact periodicity, so the resulting nonconstant prime-length word cannot qualify for the exception.",
    "compute": "Recover every nonadjacent pair at n=9,15 by sorting rotation-minimum ranks. For each predecessor x, delete one bit anywhere in six copies of x for n=53, or delete or insert one bit anywhere in four copies for n=59,61. Canonicalize and deduplicate. For a seed of rank r, let b be the least later first-occurrence rank among its nonconstant one-flip neighbor necklaces, or infinity if none. Ask SAT for a nonconstant z with rk(z)<b and rk(rot^j(z))>r for every j.",
    "progress_signal": "Any model proves the true successor lies before every later neighbor. Minimize rk(z) to obtain that successor; report both words and ranks, the minimum Hamming distance over rotations, and the UNSAT certificate for the open rank interval."
  },
  {
    "idea": "Look for a failure of the stronger first-occurrence claim at n=41,43,47 where changing the minimizing rotation preserves necklace adjacency.",
    "why": "The reported checks at these lengths establish adjacency in Q_n, not necessarily distance one between the displayed words. Two equally long maximal zero runs give a one-bit flip two plausible starting positions for the new first occurrence.",
    "compute": "Use seeds 0^a 1^b 0^a 1^c 0^d 1^e with 3<=a<=5, 1<=d<a and positive b,c,e summing to n-2a-d. For each seed's minimum rank and each s=4,...,10, take the midpoint C of its aligned rank block of size 2^(s+1). Scan outward from C-1 and C for the nearest first-occurrence rank in each half, testing all rotations. Keep cuts with hits u and v on both sides.",
    "progress_signal": "The hits are consecutive. Across this cut their words differ in one bit exactly when u+v=2C-1: flipping that Gray bit complements the lowest s+1 rank bits. An unequal sum with minimum rotational distance one refutes only the stronger claim. A smaller-rank rotation for each skipped rank makes the certificate independently checkable."
  },
  {
    "idea": "Search the entire high-rank tail at n=53 where as many as five even-length runs of ones compete to determine the first occurrence.",
    "why": "Write a cyclic word in blocks 0 1^a. Requiring every even a to be at least 8 selects a contiguous tail, not merely a sparse family: a shorter even gap gives a rotation with parity prefix below pi(0 1^8), while a shorter odd gap compares above it. All other zero-starting rotations match that nine-bit prefix.",
    "compute": "Enumerate cyclic compositions of 53 whose parts a+1 are positive even numbers or odd numbers at least 9. Convert each to its word, take the minimum prefix-parity rank over rotations, deduplicate and sort. Test every consecutive pair in this tail, retaining the one- and three-even-gap words as possible neighbors of the five-gap words.",
    "progress_signal": "The enumeration should contain 4,481,248 nonconstant necklaces, exactly 224 with five even gaps. A consecutive pair with minimum rotational distance greater than one certifies a prime-case failure; completeness of the tail certifies consecutiveness even across a huge rank gap. A clean run rules out this entire tail, not all of D_53."
  }
]
