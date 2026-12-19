Verifier confirmed a counterexample.

CONSTRUCTION:
Type A5, coefficient-free. Label the octagon vertices 0 through 7 in cyclic order, with all boundary edges 1. Use the initial triangulation (a,b,c,d,e)=(p04,p13,p14,p46,p06). Take the cluster monomial p27^2 p35^2000; its diagonals are nested and hence compatible. Fix the exponents of (a,b,d,e) at (-1820,98,-1900,1818) and read the coefficients at c-exponents -102,-101,-100 in that order.

VERIFIER:
VERDICT:
{
  "refutes": true,
  "reason": "The octagon diagonals p27 and p35 are noncrossing (2 < 3 < 5 < 7), so p27² p35²⁰⁰⁰ is a type A5 cluster monomial. Its coefficients on one fixed c-slice strictly decrease and then increase. This refutes slice-by-slice unimodality and, since the three exponents are consecutive, log-concavity as well.",
  "certificate": "In the seed (a,b,c,d,e)=(p04,p13,p14,p46,p06), coefficient-free Ptolemy exchanges give p27=((a+d)(1+ab+c)+ce(1+c))/(abce) and p35=b/c+1/d+e/(ad)+1/(ac). For each term of p27², subtract its exponent vector from (-1820,98,h,-1900,1818), leaving (A,B,C,D,E). The required multiplicities of the four displayed p35 terms are uniquely (B,-D-E,E,-A-E). Their contribution is the corresponding multinomial coefficient times the p27² term coefficient if all counts are nonnegative, sum to 2000, and C=A+E-B; otherwise it is zero. Summing exactly at h=(-102,-101,-100) gives K·(1377/1334,1,17084441/16572282), where K=202·binom(2001,100)·binom(1901,1820)>0. The neighbors exceed the middle by 43K/1334 and 512159K/16572282, respectively."
}

