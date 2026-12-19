{
  "action": "deepen",
  "reason": "A 13-hit window at N = 57 must pass 715 four-hit tests simultaneously. These tests use genus-one curves and apply across the full window, not just within a short seven-hit cluster.",
  "hypothesis": {
    "idea": "Every 13-element subset of {0,…,56} contains a quadruple whose rank-zero elliptic curve rules out a win.",
    "why": "For hit indices s, s+i, s+j, s+k, put T = (a+sq)/q. Then Y² = T(T+i)(T+j)(T+k) has a rational point: Y is the product of the four roots divided by q². In a normalized progression T has reduced denominator q, so each finite T fixes both q and a at that placement.",
    "compute": "For 0<i<j<k≤56, certify rank zero where possible and enumerate all rational torsion points, mapping them back to finite T on the quartic. For each placement s and each T of denominator q>1,000,000, set a=q(T−s) and count squares in all 57 terms exactly. Return any 13-hit certificate. Otherwise forbid each fully checked quadruple in a Boolean search requiring 13 selected indices. A checkable UNSAT proof excludes N=57 together with the reported small-modulus search; a surviving index set is only a target, not a counterexample."
  }
}
