{
  "action": "team",
  "reason": "The evidence favors equality. Three tests have distinct payoffs: a uniform certificate at the first open half-length n=13, a direct construction at (50,4), and an exhaustive test at (34,5) where a negative result would certify a counterexample.",
  "hypothesis": {
    "idea": "Lift the n=11 rational construction to n=13; obtain the n=27 witness over F₄ by subdividing a known n=9 witness; test the prime half-length n=19 over F₅ without a symmetry restriction.",
    "why": "The rational lift has a simple root for t outside {0,−1,−2}. For subdivision, triples (aᵢ,1,−1−aᵢ₊₁) should give P₂₇(x)=P₉(x³) with effective weights −aᵢ(1+aᵢ₊₁). The unrestricted n=19 split has only 4·5⁹=7,812,500 polynomial inputs.",
    "compute": "1. For n=13 set B=−(1−s)⁶, H=t²/(1+t). Lift D(1)=t modulo B so B divides F=H+s(Hs⁶−D)D, taking deg D≤5. Peel [[−B,z(D/H−s⁶)],[−zD,−F/(HB)]] with s=z². Replay successful rational specializations, intersect their bad-prime sets, and test the remaining fields separately. 2. In F₄ take a=(3,2,2,3,3,3,3,3,3) cyclically. The effective weights are (2,1,3,1,1,1,1,1,1), the known distance-two witness. Form the 27 weights, verify P₂₇=x²⁷ coefficientwise, convert to increments and replay (1) at k=50. 3. At (34,5) enumerate c≠0 and deg d≤8, retaining every degree-nine split be=c+s(cs⁹−d)d, including repeated factors and all unit scalings. Stop on a replayed 38-cycle; claim absence only after auditing complete split and peel coverage."
  }
}
