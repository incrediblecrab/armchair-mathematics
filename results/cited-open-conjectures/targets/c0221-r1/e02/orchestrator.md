{
  "action": "deepen",
  "reason": "The S5 sign block in multidegree (3,3,2) is the sharpest unresolved test: all five classical harmonics require a correction, and all five lift to first order. The second-order obstruction is independent of the chosen corrections.",
  "hypothesis": {
    "idea": "At least one of the five classical sign harmonics fails to lift at second or higher order in q.",
    "why": "Writing A(q)=A0+qA1, a first correction satisfies A0v1=-A1v0. A second correction exists exactly when A1v1 lies in im A0. Changing v1 by an element of ker A0 does not affect this test, since A1(ker A0) is already known to lie in im A0.",
    "compute": "Test the second obstruction exactly on a rational basis of the five-dimensional kernel. If it vanishes, settle all higher orders by starting with the full source V0 and iterating V_{k+1}={v : A1v lies in A0(V_k)} to stabilization. At the stable space V, choose T:V→V with A0T=-A1 on V; then (I-qT)^{-1}v0 explicitly lifts every v0 in V∩ker A0. If fewer than five survive, certify the loss by giving the exact classical rank r and a reproducibly indexed (r+1)-minor nonzero at an integer q modulo a stated prime. If all five lift, apply the same test to (4,2,2)."
  }
}
