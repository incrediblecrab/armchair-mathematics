{
  "action": "deepen",
  "reason": "The first round found many witnesses inside individual supports. Test whether gaps in the attainable lengths of separate blocks can combine to exclude exactly kq, without enumerating sequences in the full group.",
  "hypothesis": {
    "idea": "Combine blocks by an affine join. Give block i private coordinates of dimension d_i and a constant tag; use tags 0,e_1,...,e_{m-1}. The ambient rank is r=sum(d_i)+m-1.",
    "why": "In a kq-term zero sum, the tags force the selected length in every block to be divisible by q, and the private coordinates force each block sum to vanish. Start with blocks supported on {0,1}^d with multiplicities at most q-1: they admit no q-term zero sum, since each binary coordinate would have to be constant across all q terms. The question is whether their higher-length gaps survive composition.",
    "compute": "For q=3,4 and d=2,3,4, start with full binary cubes at multiplicity q-1 and symmetry-distinct deletions of up to three terms. Compute each block spectrum A_i={j: an indexed zero sum of length jq exists}, including 0, by exact DP. Search joins of up to eight blocks, allowing repetitions and one adjustable singleton block. For total length L, test every r<=k<=floor((L-r(q-1))/q): a counterexample occurs exactly when k is absent from A_1+...+A_m. For any hit, output the explicit tagged blocks, truncate to T=kq+r(q-1), and independently verify indexed count zero."
  }
}
