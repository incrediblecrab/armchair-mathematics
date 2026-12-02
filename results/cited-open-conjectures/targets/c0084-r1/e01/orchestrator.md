{
  "action": "team",
  "reason": "One parabolic per pair suffices: take J = D_R(x) ∩ D_R(w), where D_R denotes right descents. This J is spherical because it is contained in D_R(w). It keeps both endpoints maximal and excludes at least as many neighbors as any other admissible J, without changing any defect.",
  "hypothesis": {
    "idea": "Test three sources of a missed positive-defect neighbor in parallel: finite multiply-laced types B3, B4 and F4; simply-laced branching types D4 and D5; and affine C2 and G2 with tops of length at most 14.",
    "why": "The search target is a pair with q_w(x)=0 and positive defect above x, but with every positive-defect upward reflection neighbor missing at least one common right descent of x and w.",
    "compute": "Build each full interval [e,w] by subwords. For each vertex v, delete each letter of one reduced word in turn: strong exchange gives all lower reflection neighbors this way, including noncovers. Count incident edges to obtain q_w(v). For each qualifying x, test the common-descent condition on every upward neighbor. Return reduced words for x,w and a positive witness z, together with the degrees and right descents certifying that no eligible neighbor has positive defect."
  }
}
