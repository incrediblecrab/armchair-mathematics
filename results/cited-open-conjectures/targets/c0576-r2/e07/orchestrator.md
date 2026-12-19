{
  "action": "deepen",
  "reason": "The anchor exclusion reduces the remaining small-height search to two cases: at most two heavy rank-three flats, or all heavy flats inside one hyperplane. This makes an exhaustive test more useful than another seed search.",
  "hypothesis": {
    "idea": "On the freely extended Fano dual, decide whether any integral nef class with rank-two heights zero and a≤8 has V>0 and Q<0. Allow rank-three heights above three.",
    "why": "Call R heavy if z(R)≥3. If two heavy flats R,S span a hyperplane H, packing on [R∩S,H] gives z(H)≥z(R)+z(S)≥6. A heavy U outside H would then force a≥z(H)+z(U)≥9 by packing on [H∩U,E], since z(H∩U)=0. Thus every heavy flat lies in H. If no such pair exists, the verified anchor cut forbids a third heavy flat.",
    "compute": "Branch up to symmetry on a containing hyperplane or on at most two pairwise-spanning heavy flats. Keep all other heights variable. Impose every interval witness together with V≥1 and Q≤−1 in the same mixed-integer feasibility test. With rank-two heights zero, the point and line blowup formulas for V and Q have only univariate height terms and terms b_H f(c_R) for R⊂H; integer height selectors linearize these exactly. Verify any survivor by rational interval witnesses, Chow degree and independent LLPP Euler evaluation. Report an exclusion only for branches proved infeasible."
  }
}
