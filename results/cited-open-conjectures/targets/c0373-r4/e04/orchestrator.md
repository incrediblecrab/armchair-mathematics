{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. The flattest part of the row is still worth testing at much larger sizes: its observed location lies above n/2, where an exact formula avoids computing the whole row.",
  "hypothesis": {
    "idea": "Test whether the ratio maximum near k=(2−√2)n becomes unstable just before the stopping order, especially at sizes on either side of powers of two.",
    "why": "For 2k>n, the proposed shortcut is P_{n,k}=Σ_{t=k}^n (−1)^{t−k} binom(n,t)^2 (n−t)! binom(2t−1,t−k). In the Poissonized discrete Bessel determinant, terms beyond the trace start above degree n in this regime. Differencing adjacent cumulative traces gives the single sum. An order-r entry then needs only 2r+1 exact counts.",
    "compute": "Verify the identity by coefficient extraction and against known exact rows first. For n=2^m−1, 2^m, 2^m+1 with m starting at 11, test a window around round((2−√2)n) through r=ceil(log2 n)+2, padding by r sites on each side. Use exact counts and outward-rounded ratio bounds; widen the window if its maximum is at an endpoint. Rebuild any strict negative from the three exact predecessor entries. Report a positive local test only as such, not as a whole-row certificate."
  }
}
