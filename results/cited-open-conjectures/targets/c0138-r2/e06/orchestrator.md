{
  "action": "deepen",
  "reason": "The closest known case is quintic, but the deepest quintic search covered only positive defects and denominators with an invertible fifth-power map. Both gaps can be closed in one sweep without a radicand or defect cap.",
  "hypothesis": {
    "idea": "Test every quintic denominator q through 2^17, with a first complete checkpoint at 2^16. Enumerate residues of p rather than extracting fifth roots, so neither defect sign nor any root branch is lost.",
    "why": "Write d=p^5−kq^5 and D=|d|. For either sign, a hit requires D^15 k^8<q^20 and D³p^8<2q^12. The second bound gives p<q². For k>2^20 throughout the proposed range, the first gives D<q/2. Thus p mod q determines the signed defect uniquely, and one lift modulo q² suffices to enumerate p.",
    "compute": "For k≤2^20 enumerate certified convergents through the denominator cutoff. For larger k, loop over units r mod q, take d as the centered residue of r^5 mod q, and discard |d|^15(2^20)^8≥q^20. Write p=r+tq and solve 5r^4 t≡(d−r^5)/q mod q, retaining every solution 0≤t<q, including all branches when 5 divides q. Require k=(p^5−d)/q^5 to be integral and eligible, then compare min(p^5,kq^5)^2 with (|d|pkq)^3 exactly. Recover 23/9 as a control; report an exact certificate for any hit or the last fully exhausted denominator."
  }
}
