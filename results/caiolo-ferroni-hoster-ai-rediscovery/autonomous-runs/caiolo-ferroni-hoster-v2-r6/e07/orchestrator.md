{
  "action": "deepen",
  "reason": "The rank-5 paving-wing certificate stops where a triple can span a fourth point. A Veronese construction crosses that boundary while keeping every proper flat explicit, so it can test whether four-circuits through the 2-sum point destroy real-rootedness.",
  "hypothesis": {
    "idea": "In PG(2,q), take the union of k lines through a center c, map each point [u:v:w] to [u²:v²:w²:uv:uw:vw], and truncate the resulting matroid to rank 5. Form a 2-sum of two such wings, marking c on one side and a noncentral point on the other. Vary q and k independently between wings.",
    "why": "Every selected line with at least four points gives four-circuits. At k=2 the center lies on both long lines, while a noncentral mark lies on only one. At k=q+1 every point has the full projective-plane line profile. Pairing these extremes tests an asymmetry absent from the paving certificate.",
    "compute": "Start with primes q=3,5,7,11 and k=2,3,q+1, using slopes 0 through k−1 for partial pencils and all directions for the full pencil. Enumerate pointed flags exactly: a collinear triple spans its selected line, a noncollinear triple is closed, and a rank-4 flat is either a selected line containing at least three points plus one off-line point, or four points with no three collinear. Pair the wing profiles and Sturm-count the distinct negative roots of each squarefree gamma quartic against its degree. For any deficit, record the two pencils and marks and independently recompute H* by A H*=Z before reporting a counterexample."
  }
}
