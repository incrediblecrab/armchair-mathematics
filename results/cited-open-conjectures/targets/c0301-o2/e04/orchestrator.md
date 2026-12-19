{
  "action": "deepen",
  "reason": "Test all 28 rank-five boundaries at level 3 up to reversal. This covers separated interior labels absent from the rank-five cap tests, and three full periods distinguish a wrong first product block from a failure of periodicity.",
  "hypothesis": {
    "idea": "A sparse rank-five boundary with load on separated interior rows may expose a discrepancy that the symmetric cap family misses.",
    "why": "At fixed level, moving boundary load changes which paths attain the maximum without changing the predicted modulus. Testing every boundary avoids guessing which placement matters.",
    "compute": "For n=5 and k=3, compute each admissible-array series through weight 48 by exact diagonal transfer, using each cell’s frequency plus the maximum predecessor load and rejecting loads above 3. Compare every coefficient with the independently expanded RHS. Recover Euler exponents from the array counts alone and test e_r=e_{r+16} for 1≤r≤32. If either test fails, independently recount through the first failing weight and report the boundary and exact unequal values, identifying which conjecture they refute."
  }
}
