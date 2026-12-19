{
  "action": "deepen",
  "reason": "At n=8195 the stalled search used only the two ends of the profile. Since n−3=8192 is a power of two, the known end bits also force central bits. This gives a second set of constraints for extending the search without assuming reflection symmetry.",
  "hypothesis": {
    "idea": "Test whether the forced zero blocks at the ends and center of n=8195 propagate until only the constant profile survives.",
    "why": "The unique normalized outer assignment at h=8147 must be all zero, since the zero profile survives. Modulo 4, (1−X)^8192 ≡ 1+2X^4096+X^8192, so the four windows force F(4096),…,F(4099)=0. At p=4093, write 8192=2p+6. Both outer blocks vanish, leaving four sixth differences on F(4093),…,F(4102) zero modulo p. Each has absolute value at most 32, so all vanish exactly. This ten-bit profile has degree at most five; the seven-point prime-window test forces it constant, hence zero.",
    "compute": "Reproduce the outer assignment, then extend the center using p=4091 and 4079. For each prime p just below 4096, put r=8192−2p and use (1−X)^8192 ≡ (1−X^p)^2(1−X)^r modulo p to constrain the left, central and right blocks jointly. Retain every compatible assignment. Resume the h=8123 join with two streamed lists of 2^24 strip assignments rather than enumerating their Cartesian product. For any full nonconstant survivor, output its selected weights and recompute M_0 through M_3 over the integers; if the search stalls, report the exact block boundaries and survivor count."
  }
}
