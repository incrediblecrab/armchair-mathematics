{
  "verdict": "possibly settled",
  "flags": [
    {
      "id": "https://github.com/lefttosolve2/open-math-agents/pull/182743",
      "kind": "settles",
      "why": "The PR cites the source and reports a kernel-accepted proof involving “cube-subspace rigidity for all odd m >= 5,” but it does not say whether that lemma covers dimension m−1 as well as m."
    },
    {
      "id": "arXiv:2505.04061",
      "kind": "same or special case",
      "why": "For q=2^m, scaling a dimension-m cube subspace by the inverse of a nonzero member gives a size-q set containing 0 and 1 with all nonzero differences in the cube subgroup, which has multiplicative doubling one; the stated criterion does not cover size q/2."
    },
    {
      "id": "arXiv:2203.16081",
      "kind": "same or special case",
      "why": "Since 3 divides q+1 for q=2^m with m odd, the cited generalized Paley theorem on canonical maximum cliques covers the size-q case, but the abstract gives no containment bound for additive cliques of size q/2."
    },
    {
      "id": "arXiv:2106.01522",
      "kind": "same or special case",
      "why": "The generalized Paley extension of the size-q subfield theorem cited here gives the dimension-m case for cube differences, not the dimension-(m−1) case."
    },
    {
      "id": "arXiv:2103.09438",
      "kind": "related",
      "why": "Its divisibility criterion gives clique number 2^m for the cubic Paley graph on 2^(2m) vertices when m is odd, but a clique number does not identify which subspaces lie on a spread line."
    },
    {
      "id": "arXiv:2101.09652",
      "kind": "related",
      "why": "It proves that a particular subfield is a maximal clique in a cubic Paley graph of order q³, not that every cube subspace of either target dimension lies in a subfield multiple."
    },
    {
      "id": "arXiv:2209.00864",
      "kind": "related",
      "why": "Maximality of subfield cliques rules out enlarging those cliques but does not rule out other large additive cliques."
    },
    {
      "id": "arXiv:2403.04312",
      "kind": "related",
      "why": "It constructs maximal cliques from power residues over shifted subfields rather than classifying all additive cliques of the two specified sizes."
    },
    {
      "id": "arXiv:2110.07176",
      "kind": "related",
      "why": "It studies when maximum cliques in pseudo-Paley graphs have subspace structure, not when a subspace consisting of cubes must lie on one line."
    },
    {
      "id": "arXiv:2302.00745",
      "kind": "related",
      "why": "It gives canonical-clique and stability results for Peisert-type graphs, but the excerpt states no stability conclusion for size-q/2 subspaces in the cubic graph."
    },
    {
      "id": "arXiv:2306.00391",
      "kind": "related",
      "why": "It classifies maximum cliques in certain extremal Peisert-type graphs without identifying those graphs with the cubic graph in question."
    },
    {
      "id": "arXiv:2503.09914",
      "kind": "related",
      "why": "Its unique maximal clique is specified by a point and its neighbors on a line in a Desarguesian net, a different hypothesis from being an additive subspace of cubes."
    },
    {
      "id": "arXiv:1306.6050",
      "kind": "related",
      "why": "Its multiplicative-subgroup difference graph gives the clique formulation of the cube condition, but its results concern clique and chromatic numbers rather than line containment."
    },
    {
      "id": "arXiv:2207.01027",
      "kind": "related",
      "why": "It bounds dimensions of subspaces with restricted intersections with partial spreads, but states no such bound for subspaces contained in the cubes."
    },
    {
      "id": "arXiv:1405.6926",
      "kind": "related",
      "why": "It describes the spread elements that meet a given subspace without imposing the cube condition or concluding that only one spread element meets it nontrivially."
    },
    {
      "id": "arXiv:2605.22194",
      "kind": "related",
      "why": "It uses Moore matrices to describe intersections of two Desarguesian spreads, not additive subspaces contained in the cube set."
    },
    {
      "id": "2611.18358",
      "kind": "related",
      "why": "This citing paper classifies quadratic APN functions with specified self-equivalences in dimension ten, not subspaces of cubes even in that dimension."
    }
  ],
  "note": "Duplicate records are listed once; the decisive missing detail is whether the PR's rigidity lemma applies to every dimension-(m−1) cube subspace, without assuming it extends to one of dimension m."
}