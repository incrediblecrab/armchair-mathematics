{
  "verdict": "no hit settles it",
  "flags": [
    {
      "id": "10.48550/arxiv.2610.34548",
      "kind": "same or special case",
      "why": "The supplied quotation locates this prediction after Theorem 9.23 in the source paper; the abstract says its theorems are machine-checked, not that this prediction is a theorem."
    },
    {
      "id": "10.4230/lipics.fscd.2026.18",
      "kind": "related",
      "why": "It proposes an induction rule allowing negative occurrences at smaller arguments, which is different from deriving the negated atom required by the quoted rule."
    },
    {
      "id": "10.4230/lipics.csl.2021.17",
      "kind": "related",
      "why": "It studies proof trees for evaluating queries with negation and fixed-point induction, but gives no finite-derivability result for the atom in question."
    },
    {
      "id": "10.48550/arxiv.2006.07940",
      "kind": "related",
      "why": "It connects fixed-point semantics with cut-free derivability in infinitary truth calculi, without deciding whether the quoted negative branch has a finite derivation."
    },
    {
      "id": "10.48550/arxiv.2603.04015",
      "kind": "related",
      "why": "It establishes the complexity of provability for inductive definitions in a calculus allowing infinite proof paths, not the nonadmissibility of this rule."
    },
    {
      "id": "10.48550/arxiv.cs/0501025",
      "kind": "related",
      "why": "Its result concerns when non-monotone inductive definitions can be split into smaller definitions, not whether a negated fixed-point atom is derivable."
    },
    {
      "id": "10.48550/arxiv.1810.07437",
      "kind": "related",
      "why": "It constructs a partial truth predicate that cannot be extended to a full one in a model of compositional truth, rather than ruling out a finite derivation in the source calculus."
    },
    {
      "id": "10.48550/arxiv.2504.01388",
      "kind": "related",
      "why": "It compares what ordinary, cyclic, and infinitary derivations prove in GLP, but does not identify the quoted rule in that comparison."
    },
    {
      "id": "10.48550/arxiv.2611.35965",
      "kind": "related",
      "why": "It obtains topological completeness by adding non-well-founded derivations to QGL, not by establishing a finite-proof obstruction for the quoted branch."
    },
    {
      "id": "https://github.com/lefttosolve2/open-math-agents/pull/170965",
      "kind": "related",
      "why": "The formalization concerns a structural fixed-point theorem about reference graphs and semantic paradoxes, with no stated result about admissibility of the quoted rule."
    },
    {
      "id": "arXiv:2506.22326",
      "kind": "related",
      "why": "It treats arithmetic induction without assuming bivalence, but does not discuss the negative branch or its fixed-point atom."
    }
  ],
  "note": "The quotation leaves the rule unnamed, and no supplied hit shows either that the rule is admissible or that the proposed obstruction rules it out."
}