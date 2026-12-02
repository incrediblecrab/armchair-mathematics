Verifier confirmed a counterexample.

CONSTRUCTION:
Take t000's family (WWWBB)^(n-1)WWBBB at n=2, modulo rotation. Explicitly P=WWWBBWWBBB. For every k>=1, repeat its ten bits k times (B=1, W=0); a cycle root for P^k has parts 10k-i+e_i for i=1,...,10k. At k=1 this is (9,8,7,7,6,4,3,3,2,1).

VERIFIER:
VERDICT:
{
  "refutes": true,
  "reason": "P=WWWBBWWBBB has 10 distinct rotations, so it is primitive of length 10. Its limiting generating function has reduced denominator degree 5.",
  "certificate": "The staircase construction gives the k=1 root (9,8,7,7,6,4,3,3,2,1). Write m=10k and label an original row of size m-j by j. From a root of length L, the first label must satisfy j<=m-L+1. After playing j, the next label h must satisfy h<=j+2: the played size becomes the new length, and each surviving row gains one. Equal labels are indistinguishable and usable up to their multiplicity. These rules are exact at every fixed depth for sufficiently large k: after s moves the length is at least m-1-s, whereas newly created rows have size at most s. If G counts these inverse walks from all roots by length, H=(1-x)G, since each vertex of level at most d ends exactly one length-d inverse walk.\n\nFor each rotation, cut at the first missing label r>=2. Enumerating legal words on labels below r by length, split by absence or presence of r-1, gives respective totals over the rotations A=10+13x+15x^2+16x^3+12x^4+6x^5 and B=4x+14x^2+25x^3+34x^4+30x^5+18x^6. Labels above the cut can occur only in one contiguous block inserted after the unique r-1, starting at r+1. Successive five-label multiplicities are (1,2,1,1,0) or (1,1,2,1,0). For either tuple, enumerating words starting at relative label 1, split by absence or presence of label 4, gives a=1+x+2x^2+3x^3+3x^4 (including the empty word) and b=2x^3+6x^4+9x^5. Thus the continuation satisfies F=a+bF and G=A+BF.\n\nSimplifying gives H=(10+7x+16x^2+10x^3-18x^4-49x^5+18x^6+6x^7)/(1-2x^3-6x^4-9x^5). Both leading coefficients survive modulo 5, where the monic Euclidean remainders end in x^2+x+3, x+3, 1. Hence the fraction is reduced."
}

