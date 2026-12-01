{
  "action": "team",
  "reason": "Run an algebraic search for cancellation alongside an independent calculation from the solitaire map. Theorem 1.2 makes a finite exact certificate possible: two rational functions within its degree bounds that agree through degree 3p, where p = |P|, are identical by cross-multiplication.",
  "hypothesis": {
    "idea": "Summing over the p recurrent phases may cancel a denominator factor. Test for cancellation rather than just measuring the degree of an unreduced denominator.",
    "why": "A polynomial gcd detects cancellation exactly. Searching primitive words in increasing length avoids assuming which bead patterns favor it.",
    "compute": "Team 1: use the paper's rational-function construction to enumerate primitive necklaces modulo rotation, reduce each fraction over Q[x], and retain the first degree drop. Team 2: compute level counts independently by inverse moves: at a partition with r parts, remove one part of distinct size q >= r-1, increment the remaining parts, and append q-r+1 ones. Count depth-d paths from all cycle roots; subtract the depth-(d-1) count to obtain the exact level-d count. Team 3: certify stabilization through d=3p using k=7. Set m=kp and write recurrent rows as m-i+b_i. After s<3p inverse moves there are at least m-1-s parts, so an eligible original row must have i<=2s+3, and a newly appended row, of size at most s, is ineligible. Use this to prove the same phase-by-phase reverse choices for all k>=7, then certify any candidate against coefficients 0 through 3p."
  }
}
