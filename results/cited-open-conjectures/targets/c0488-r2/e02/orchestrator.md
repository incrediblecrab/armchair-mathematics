{
  "action": "deepen",
  "reason": "A residual Hilbert-function argument appears to rule out every 22-point counterexample at (d,m,r)=(3,4,19), not just the families searched. Verify it before spending more runs on this target.",
  "hypothesis": {
    "idea": "Link a hypothetical 22-point set Z inside a complete intersection chosen according to whether its quadrics share a factor. In both cases the residual scheme is too long for its quadratic Hilbert function.",
    "why": "If two quadrics are coprime, complete them with two kernel cubics to a (2,2,3,3) intersection X. Its residual Y has length 14, but liaison gives H_Y(2)=H_X(2)−22+H_Z(3)≤13−22+16=7. Otherwise the at least three independent quadrics share a linear factor L. Outside L their complementary linear factors cut out at most a line, so there are b≤3 outside points: four would force that line into the cubic base locus. Those b points impose independent conditions on quadrics, hence H_{Z∩L}(3)≤16−b. Link Z∩L inside L by three restricted cubics. Now Y has length 5+b, but H_Y(2)≤10−(22−b)+(16−b)=4.",
    "compute": "Verify both contradictions after Artinian reduction of Y; in each case its ideal through degree three is already Artinian because it contains the reduced complete-intersection equations. Write h=ΔH_Y. For H_Y(2)≤7, h(1)≤2 bounds length by 9 via two cubics or fewer; h(1)=3 gives h(2)≤3 and Macaulay growth with Gotzmann persistence bounds the remaining tail by 3,2,1, giving length at most 13; h(1)=4 gives h(2)≤2 and an even shorter tail. For H_Y(2)≤4, h(1)≥2 gives h(2)≤1 and h(3)=0, while h(1)≤1 bounds length by 3. Check liaison without assuming Y reduced. If verified, the logged 21-point construction proves equality at this parameter."
  }
}
