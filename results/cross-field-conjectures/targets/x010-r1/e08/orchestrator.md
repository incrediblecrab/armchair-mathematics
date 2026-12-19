{
  "action": "deepen",
  "reason": "Test a one-sided discontinuity rather than another fixed-rate grid. Lowering the rate preserves every feasible moment pair, but it can delete a double leaf root from the dictionary. The family below makes that root carry positive mass.",
  "hypothesis": {
    "idea": "Let h=(1/2,-1/2), y=(-1,1/7), x=(1,1), and Pδ=conv{h,y,x±δ(1,-3)} for 0<δ<1/4. At r=3 the path x–h–y has masses (1/6,4/9,7/18), cables (1/3,7/27), and moments (2/3,2/7). Test whether this pair escapes the dictionary frontier at r=3−ε.",
    "why": "On the short side, K_h(x+z(1,-3))=−6z² at r=3. Lowering r by ε subtracts ε(1/2+z)(1−3z), so this leaf equation has no root anywhere on that side. Yet the same masses and sites remain exactly feasible with J′ij=(1−ε/2)Jij+(ε/2)pipj. The missing root alone is not a separation: other dictionary sites may compensate.",
    "compute": "Start with δ=1/8,1/16,1/32. Enumerate all one-sided limits of dictionary sites as r approaches 3 from below, then test whether their downward moment region contains (2/3,2/7). For a promising δ, take rational ε>0 and certify a strict separating support bound on the full dictionary at that actual rate, not just at the limit. Scale v by √(7/3) to turn the separation into a capacity gap. If the initial pairs are dominated, vary y along the exact second-leaf branch y=(1/[2(1−t)],−1/[2(1−3t)]), t>1, retaining the same double-root mechanism."
  }
}
