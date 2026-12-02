{
  "action": "deepen",
  "reason": "An exhaustive polynomial search can test all circuits, not just repeated-half words. At k=18 it needs only 86,436 polynomial factorizations over F₇ and 419,904 over F₉. A witness settles the field; a proved exhaustion with no witness gives a counterexample.",
  "hypothesis": {
    "idea": "Parametrize the full shear product of a closed word instead of prescribing its first half. Test (18,7) and (18,9) first, then (38,4), the first uncovered F₄ level.",
    "why": "Write n=2r+1, k=2n−4 and s=z². For a product T of 2n alternating nonzero shears, upper first, closure requires T≡I mod zⁿ. Since det T=1, det(T−I)=2−tr T is divisible by z²ⁿ. The leading coefficient of tr T is the nonzero product c of the increments, so tr T=2+c sⁿ. Parity and the entry degrees therefore force T=[[1+s^(r+1)A,zⁿB],[zⁿC,1+s^(r+1)D]], where A=c sʳ−D, deg D=r−1, and deg B=deg C=r. The determinant equation is exactly BC=c+sAD. Diagonal conjugation makes B monic without losing a word.",
    "compute": "Verify the necessary congruence from both coordinate chains of (1). Enumerate nonzero c and every D of degree r−1. For each monic degree-r divisor B of c+sAD, including divisors with repeated factors, set C=(c+sAD)/B. Peel T by leading-term cancellation, requiring 2n alternating nonzero shears and identity remainder. Replay the first witness directly in (1). If none passes, retain exact enumeration counts and prove peeling recovers every eligible word before claiming exclusion. Use r=5 for F₇ and F₉; r=10 for F₄ needs only 2,359,296 pairs (c,D)."
  }
}
