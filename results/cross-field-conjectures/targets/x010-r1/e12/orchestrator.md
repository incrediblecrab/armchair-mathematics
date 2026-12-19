{
  "action": "deepen",
  "reason": "The 618 domination certificates compare against the interior cycles, not their vertical splits. Splitting preserves A, strictly increases B, and puts the new design on two triangle sides. When those sides have slopes of the same sign, an exact comparison needs only the dictionary sites on those sides.",
  "hypothesis": {
    "idea": "Split the interior site of each surviving four-cycle into the two endpoints of its vertical chord. Test whether the resulting A falls outside the dictionary’s attainable interval on the exposed face.",
    "why": "Write v₃=θv₊+(1−θ)v₋ and q₃=ΣⱼJ₃ⱼ/p₃. Since ρ is the cycle’s top eigenvalue, q₃≤ρ. Split the mass and each incident cable in proportions θ,1−θ, and join the clones by a cable of weight p₃θ(1−θ)(ρ−q₃). This satisfies (2.1) and adds exactly p₃(v₊−v₃)(v₃−v₋) to B. The upper and lower chord-end sides cover all three original vertices. Writing their lines as v=m₊u+b₊ and v=m₋u+b₋, their nonnegative slack product gives m₊m₋A+B≤−b₊b₋, with equality after splitting.",
    "compute": "Use the logged ρ=3/2 triangle as a control: the split gives (1/2,3/2), exactly matched by 5/8 of the reported (4/5,4/3) dictionary design and 3/8 of the vertical axis pair. For the other cycles with m₊m₋>0, compute the exact minimum and maximum A on the two-side dictionary face, retaining the shared vertex, all leaf roots, and all cross-cables. A strict endpoint violation certifies a counterexample after scaling v by √(A/B): positivity of both face coefficients rules out domination anywhere off the face."
  }
}
