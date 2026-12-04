{
  "action": "deepen",
  "reason": "The remaining 675 placements in tier (10,8) can reuse the (10,7) screen. At scale 16, lowering any one of the eight high capacities from 3 to 2 gives a previously tested (10,7) box. An avoiding assignment must survive all eight demotions, with the same active light labels.",
  "hypothesis": {
    "idea": "Every (10,8) placement forces a 64- or 320-term zero-sum. Intersect the eight demotion screens before lifting to modulus 8, then test mixed packets only for surviving assignments.",
    "why": "The scale-eight ceiling vector is (7×8,5×2,3×2). The deficit of 25 permits at most three packet losses; a high or medium type can lose at most one. By monotonicity it suffices for the homogeneous screen to test 244 minimal boxes: 220 with losses on three distinct types, 22 with a double light loss and a single loss elsewhere, and 2 with a triple light loss. The first 220 retain both scale-16 lights; the other 24 retain one.",
    "compute": "For each minimal box, match all eight demotions under affine normalization, using joint-light survivors when both lights are active and one-light survivors otherwise. Lift the intersection modulo 8 and test for 8 or 40 packets. If a box avoids both, restore the actual multiplicities before testing mixed selections: exactly three packet losses leave just one further term to subtract, while boxes with fewer losses must be checked separately if not already excluded by dominance. Claim a counterexample only for an explicit length-635 sequence with full indexed count F(320,0)=0."
  }
}
