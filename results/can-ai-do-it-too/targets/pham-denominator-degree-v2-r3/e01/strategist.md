[
  {
    "idea": "Test P=UUVV with S=WBB, T=WWBB, U=ST and V=TS. This length-28 candidate has a predicted denominator degree of at most 21.",
    "why": "The cyclic sequence of S,T blocks has exactly one TT, so P is primitive. Yet U and V have the same polynomial for continuing from one block boundary to the next: their scalar continuation factors multiply in opposite orders. Each block type occurs once in an even position and once in an odd position, forcing a cancellation.",
    "compute": "For a rotation with periodic bits b_i, label original rows by h=i-b_i. The reverse rule allows the first label h<=2-b_p and each subsequent label h'<=h+2. Count words in increasing label order: if r copies of h are used, insert them into s=c_(h-1)+c_(h-2)+1[h<=2-b_p] slots, with weight binom(s+r-1,r)*x^r, respecting the available multiplicity. Beyond the initial threshold, the only continuing count pair at an S or T boundary is (1,0). The within-block multiplicities are (2,1,0) and (1,2,1,0), giving continuation factors x^2+2x^3 and x^2+2x^3+3x^4 respectively. Let F be their product.",
    "progress_signal": "At each macroblock boundary write G_i=E_i+F*G_(i+1), where E_i depends only on whether the block is U or V. In every cyclic shift of UUVV the alternating sum of the four E_i is zero. Thus 1+F divides the four-block numerator, leaving Q=(1-F)(1+F^2), of degree 21. Every rotation reaches such a boundary or terminates. An independent exact certificate is a reduced fraction of degrees at most (56,21) matching the definition-derived coefficients through x^84: Theorem 1.2 makes that prefix sufficient by cross-multiplication."
  },
  {
    "idea": "Look for a pole that survives in individual rooted trees but disappears when opposite rotations are summed. Test primitive P=U complement(U) for 4<=|U|<=10.",
    "why": "The half-turn pairs every rotation with its color complement. The paper's complementary examples share denominators without necessarily sharing numerators, so test for opposite residues rather than assuming the two trees are isomorphic.",
    "compute": "Use the row-label count above to compute each unpruned root function g_t separately, then prune its cycle branch as h_t=g_t-x*g_(t+1). Form the least common denominator L of the reduced h_t. Keep cases with deg L=|P|, factor L, and for each irreducible factor q test the paired polynomials L*(h_t+h_(t+|U|)) modulo q.",
    "progress_signal": "Some L*h_t is nonzero modulo q, but every opposite-pair sum is zero modulo q. Then q cancels from H_P=sum h_t despite being necessary before aggregation. Record P, q and the reduced sum; this distinguishes the mechanism from a degree drop already present at every root."
  },
  {
    "idea": "Test for cancellation at a single boundary in asymmetric two-run necklaces P=B^a W^b, with 3<=a<b<=30. Prioritize pairs where a-1 and b-1 have a common divisor.",
    "why": "There is only one B-to-W boundary per period, so neither repeated macroblocks nor complementary half-turns explain a drop. The two constant-color stretches instead apply powers of the same single-row transfer. A common factor in its termination and continuation equations would remove a pole before any rotations are summed.",
    "compute": "Start just after the unique boundary in count state (1,0). Process the multiplicities: b-1 ones, a two, a-1 ones, then a zero. Let E count paths ending the period in (0,0) and F those ending in (1,0). These are the only end states, so the exact boundary function is E/(1-F). Compute gcd(E,1-F) over the rationals for each pair.",
    "progress_signal": "A nonconstant gcd is sufficient: every rooted function is a polynomial plus a polynomial multiple of this one boundary function, and deg F<=a+b. Report the first pair, E, F and their gcd as a certificate. A unit gcd throughout rules out this particular single-boundary mechanism in the tested range."
  }
]
