{
  "action": "deepen",
  "reason": "A bounded cubic shell cost along one late sequence gives an L³ bound at those times, not between them. Pursue the forced sequential continuation criterion: it would extend the unforced obstruction to all admissible forces without assuming an interval-wide L³ bound.",
  "direction": "bound",
  "hypothesis": {
    "idea": "At bounded-L³ times tₙ ↑ T, rescale by rₙ = √(T−tₙ). Split the rescaled initial velocity at amplitude one and apply the Leray projection: the high-amplitude part is uniformly bounded in L², the low-amplitude part in L⁴. Subtract the heat evolution of the L⁴ part.",
    "why": "The full rescaled L² norm need not be bounded. The remainder starts with bounded energy, the subtracted heat flow stays bounded in L⁴, and the rescaled force is O(rₙ^(3/2)) in L∞ₜL²ₓ. These are enough to close a uniform remainder energy estimate on the fixed rescaled window.",
    "compute": "Derive that estimate and use it to obtain strong local L³ compactness. Then verify separately that the shrinking-ball terminal trace passes to the limit as zero and that forced epsilon-regularity preserves nonzero concentration at a singular center. Both are needed before applying backward uniqueness to the unforced limit."
  }
}
