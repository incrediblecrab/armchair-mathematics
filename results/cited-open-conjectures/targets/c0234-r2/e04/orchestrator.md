{
  "action": "deepen",
  "reason": "The even-half-length case appears to admit an exact decision test too. Unlike another restricted search at (5,97), a zero count here would exclude every target circuit, regardless of starting edge.",
  "hypothesis": {
    "idea": "For even n at k=2n−4, a length-2n circuit exists if and only if nonzero cyclic weights satisfy Q_c(z)=z^n.",
    "why": "Let A be the first n shears, starting upper, and B the inverse remaining product. Closure modulo z^n gives A−B=z^n diag(s,−t), since their leading terms occupy opposite diagonals. Equal determinants then give s A₂₂=t B₁₁; evaluation at zero gives s=t, hence A₁₁−A₂₂=s z^n. For first-half increments w_i, the continuant recurrence identifies (A₁₁−A₂₂)/s with Q_c for c_i=1/(w_i w_{i+1}) when i<n and c_n=−1/(w_n w₁). Conversely, Q_c(0)=0 says the odd and even edge products sum to zero, exactly the condition needed to recover the w_i. Negating the first-half increments in the same order makes B the reversed shear product, which swaps A's diagonals and preserves its off-diagonals. Thus the diagonal identity suffices for closure.",
    "compute": "Verify the even-degree endpoint encoding against (1), then search the smallest unsettled even n over F₄ and F₅. Normalize c_n=1 and enumerate c₁,…,c_{n−3}. The constant equation fixes c_{n−1}/c_{n−2}; the z^{n−2} equation fixes their sum. Keep every nonzero choice when these equations are dependent. Test survivors by the exact path recurrence. For a hit, verify the negated-block circuit directly by (1); for a zero, report the explicit (k,q), exhaustive counts, and reproducible enumeration."
  }
}
