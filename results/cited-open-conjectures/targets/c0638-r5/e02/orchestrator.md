{
  "action": "extremes",
  "reason": "The shoulder scans found positive gaps, but neither located the weakest inequality in a complete row. The predicted minimum near k = 0.586n lies in the range where the uncorrected Charlier counts are exact, so it can also be tested at much larger n.",
  "hypothesis": {
    "idea": "If k_n minimizes the interior ratio R, test whether k_n/n approaches √2/(1+√2) and n(R[n,k_n]−1) approaches (1+√2)².",
    "why": "For k/n near c, the proxy A gives n(R_A−1) approaching 2/c + 1/(1−c), with that unique minimum. This predicts both a location and a margin; A being an upper bound does not imply either prediction for P.",
    "compute": "Compute complete exact rows at n = 64, 128, 256, 384. Check that each sums to n!, compare all interior ratios by integer cross-multiplication, and report each minimizing k and scaled margin. At n = 512, 1024, 2048, scan the exact Charlier range n < 2k so all three neighboring counts are correction-free. If any gap is negative, independently reconstruct the three counts by Gessel determinants and report them with the signed integer gap."
  }
}
