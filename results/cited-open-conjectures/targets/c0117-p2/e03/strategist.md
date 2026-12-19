[
  {
    "idea": "Look for an odd-degree dip deep in the lower tail: d=2k+1, 7≤k≤13, k²≤m≤3k²/2, and 0≤n−m≤⌊k/2⌋.",
    "why": "At m=n the splits (k,k+1) and (k+1,k) have exactly equal weight in R=[x^d]P_m P_n. Moving one position from the short permutation to the long one can change those weights in opposite directions. Unlike the even-degree searches, there is no (k,k) term. The neighboring even degrees provide controls for whether parity matters.",
    "compute": "Use Gessel cumulative counts through row 260 and column 27, reconstructed with CRT modulus greater than 260!, then difference adjacent columns. For every pair compute the full L=[x^d]P_{m−1}P_{n+1}, R, and D=L−R at all three degrees 2k, 2k+1, 2k+2.",
    "progress_signal": "Compare D/R at the three degrees by cross-multiplication. A recurring strict minimum at the odd degree identifies a parity effect; only an explicit (m,n,d,L,R) with L<R is a counterexample."
  },
  {
    "idea": "Test the first rectangular-shape correction outside the stable upper tail: m=2r−1, d=m+n−r, 17≤r≤64, n≥m.",
    "why": "Here the stable-polynomial prediction overcounts L but not R. In the exceptional entry P_{2r−2,r−2}, the formal shape (r−2,r) straightens to minus the rectangle (r−1,r−1); tails with first part r−1 straighten to zero. After squaring dimensions, exactly Cat_{r−1}² must be subtracted. Its convolution partner is P_{n+1,n+1}=1, so this is an exact downward correction to the full D.",
    "compute": "Interpolate each stable deficit polynomial A_j(s) from s=2j,…,4j using Kauers–Wang recurrence (2), with A_0=1. Form the full stable convolution difference and subtract Cat_{r−1}², where Cat_h=binom(2h,h)/(h+1). The result is a polynomial in n of degree at most 2r. Evaluate at n=m,…,m+2r to obtain its Newton expansion about m.",
    "progress_signal": "A stable difference smaller than Cat_{r−1}² at an integer n≥m gives a witness. Conversely, nonnegative Newton coefficients exclude the entire ray. A negative Newton coefficient alone is not a witness."
  },
  {
    "idea": "Tune a strongly unequal pair so that the short permutation's disappearing top-degree term is tied with its neighbor: 28≤m≤60, n=⌊m²/c⌋ for c in {4,6,8}, d=m+k.",
    "why": "The top two short-row contributions to R are P_{n,k} and (m−1)²P_{n,k+1}. Only one top contribution, P_{n+1,k+1}, is available on the left before lower short-row degrees are included. Tuning the two right contributions to comparable size tests whether those remaining degrees compensate, rather than selecting a negative split of negligible weight.",
    "compute": "Over ⌈n/2⌉≤k<n, minimize |A−B|/(A+B) exactly for A=P_{n,k}, B=(m−1)²P_{n,k+1}. Test each minimizer and its two neighbors on either side within the sector. Use recurrence (2) for the long rows and Gessel counts for the short rows. Sum every split: R=Σ_j P_{m,m−j}P_{n,k+j} and L=Σ_j P_{m−1,m−1−j}P_{n+1,k+1+j}, over valid indices.",
    "progress_signal": "Record the deficit H=A+B−P_{n+1,k+1} and the net compensation C from all remaining terms on the left minus all remaining terms on the right. The exact threshold is C<H, since D=C−H; H>0 by itself proves nothing."
  }
]
