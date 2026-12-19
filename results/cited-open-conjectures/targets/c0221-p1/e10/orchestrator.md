{
  "action": "team",
  "reason": "The pending G(2,4) blocks at (5,5) and (6,6) are already settled. With residues (0,0,1,1), the certified formal cubic-mark nullities at (7,3) and (9,3) are 10 and 4. GL₂ row lowering injects these spaces into (5,5) and (6,6), respectively, where the summed classical nullities are exactly 10 and 4. No swap block can lose dimension. Search instead for highest weights not inherited from the cubic results.",
  "hypothesis": {
    "idea": "Test mixed-parity G(2,5) in three parallel highest-weight families with four boxes below the first row: (d−4,4), (d−4,3,1), and (d−4,2,2).",
    "why": "These families distinguish three symmetries of four marks. None is detected by row lowering from a cubic-mark space. Restricting to d−4≥6 reaches the regime where order-six deletion can act, beyond the earlier three-row tableau sweep.",
    "compute": "For z=1,…,4 zero residues, set d=5−z+2B and sweep 0≤B≤14. The cutoff follows from the pure-deletion bound: placing four marks costs at most four levels, and the S₅ top level is 10. Use highest-weight tableaux and the full polarized deletion stack of orders 2k, 1≤k≤B. Prioritize blocks with nonzero classical kernel and active order-six deletion. For any apparent rank increase, certify the exact classical rank R and exhibit an (R+1)-minor nonzero modulo a specified prime at an integer q; do not treat sampled rank ties as exclusions."
  }
}
