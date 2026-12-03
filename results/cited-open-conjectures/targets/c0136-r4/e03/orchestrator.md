{
  "action": "deepen",
  "reason": "At genus 11, the restricted family falls one factor of 5 short, but an exhaustive calculation needs only 5,604 partitions and will test every prime at once. The genus-12 witness in the log must also be withdrawn: (4,4,10,10) has degree 28, not the required 37, so its integral is zero.",
  "hypothesis": {
    "idea": "The part of D₁₁ coprime to 6 may differ from the predicted 5⁵·7³·11²·13·17·19·23.",
    "why": "Symmetry and top degree give a complete index: the positive parts aᵢ−1 must sum to 30. Thus the exact denominator LCM over partitions of 30 detects a deficit as well as an excess.",
    "compute": "For each partition λ of 30, set aᵢ=λᵢ+1, assert Σaᵢ=30+n, and compute the reduced rational integral by exact DVV with labeled multiplicities. Take the denominator LCM, strip factors of 2 and 3, and compare with the predicted product. For an excess, report a witnessing tuple and reduced fraction; for a deficit, report the exact LCM and reproducible census."
  }
}
