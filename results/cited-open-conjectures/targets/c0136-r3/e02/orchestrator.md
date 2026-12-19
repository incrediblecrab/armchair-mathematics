{
  "action": "deepen",
  "reason": "At genus 22, seven marks for p=5 and six marks for p=7 are the first places where the factorial denominator bound permits an excess. Testing the whole descendant polynomial at distinct inputs covers every tuple at once without the cancellations imposed by rotating equal marks.",
  "hypothesis": {
    "idea": "Test whether either 50! F₂₂,₇ is nonzero modulo 5 or 49! F₂₂,₆ is nonzero modulo 7, where F is the descendant generating polynomial.",
    "why": "The factorials have valuations 12 and 8, exactly one above the predicted 11 and 7. The factorial-normalized Liu–Xu recurrence is p-integral: its only variable denominators are primitive subset sums, which introduce no scalar p-denominator in a polynomial. With one fewer mark the factorial valuations drop to 10 and 6. Thus string and dilaton imply that every monomial surviving either test already has all exponents at least two.",
    "compute": "Evaluate B(g,n)=(2g+n−1)! F(g,n) by the subset recurrence over finite extensions of F_p, choosing distinct inputs with every nonempty subset sum nonzero. Start with the two minimal mark counts. On a nonzero evaluation, expand the surviving polynomial in the monomial symmetric basis to extract a tuple, then verify its valuation independently by exact DVV. If evaluations vanish, do not infer a polynomial identity; extend the screen through n=11 for p=5 and n=12 for p=7, where the factorial valuations remain 12 and 8."
  }
}
