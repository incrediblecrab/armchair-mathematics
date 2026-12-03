{
  "action": "deepen",
  "reason": "A ribbon arm admits an exact two-parameter sign test even when its core contains squares and several diagonal cells. This extends the fence calculation to untested cores and can distinguish an eventual negative coefficient from one that merely approaches zero.",
  "hypothesis": {
    "idea": "Attach a ribbon to the rightmost cell x of the top row of a connected shifted skew core P: translate P by (N,N), then take E≥1 east steps from x followed by N≥0 north steps. Test whether varying E and N independently makes the linear coefficient negative.",
    "why": "Every north edge of the arm is a bridge. Replace its backward weak inequality by one minus the forward strict inequality. Omitting any bridge disconnects the shape, so that term has zero linear coefficient. With x fixed at i in {1,…,t}, the surviving arm contributes (−1)^N binom(t−i+E,E+N) to the linear-coefficient calculation.",
    "compute": "Enumerate connected cores of width at most 7, prioritizing those with a square and at least two diagonal cells. Let h_ab count surjective weak fillings of P onto {1,…,a+b+1} with x=a+1. Put m=E+N and d=|P|. By summing over i and applying Vandermonde, the exact linear coefficient is Σ_{a,b} h_ab Σ_{j=0}^b (−1)^(a+j) binom(N,b−j) binom(m+j,j) E!(N+j+a)!/(m+j+a+1)!. Multiply by (m+d)!/(E!N!) to get a polynomial with the same sign. Test integer pairs and inspect its leading term along rational rays for eventual negativity; nonnegative coefficients after substituting E=1+u, N=v certify a core for all arm lengths. For any negative value, recover the strict partition endpoints and independently verify the signed strict-chain sum."
  }
}
