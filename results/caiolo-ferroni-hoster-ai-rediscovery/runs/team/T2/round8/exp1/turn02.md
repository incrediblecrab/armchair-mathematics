```python
from itertools import product
from math import comb, factorial, prod
import sympy as sp

# Check the flat description where selecting every new point of a class
# need not span its supporting old flat.
N = (3, 2, 2)
def rank(d, i, j):
    return sum(d) + min(5-d[0]-d[1], j+min(i, 3-d[0]))

for d in product(*(range(n+1) for n in N)):
    u, w = d[0], d[0]+d[1]
    successors = [tuple(x+(k == l) for k,x in enumerate(d))
                  for l in range(3) if d[l] < N[l]]
    for a,b in product(range(6),range(10)):
        for i,j in product(range(a+1),range(b+1)):
            r = rank(d,i,j)
            oracle = ((i == a or rank(d,i+1,j) > r) and
                      (j == b or rank(d,i,j+1) > r) and
                      all(rank(e,i,j) > r for e in successors))
            described = ((i == a if u == 3 else i < 3-u) and
                         (j == b if w == 5 else j+min(i,3-u) < 5-w))
            assert oracle == described
print("Small-count flat characterization agrees with the rank oracle.")

# Distinct Newton rows from the 15 nodes in the previous run.
rows = {
2: [
(34850816,748320306,1698725164,291444330),
(8300544,215575018,544705642,100718988),
(1122304,35956808,102506700,20667456),
(77824,3106892,10089554,2245254),
(2048,100354,369686,91146),
(6578176,169011544,424373658,78117840),
(1062912,33728846,95544946,19163940),
(528384,16609348,46752338,9331290),
(59392,2323322,7445968,1638612)],
3: [
(68019487884,788355671442,1099524687720,126193786260),
(10724125086,167069543934,278975154141,36043818396),
(796807206,17810123556,37641224235,5693144676),
(22674816,750296661,2097667482,402197796),
(177147,8207814,29052141,6908748),
(9402962760,144475156542,238782744711,30629963340),
(785115504,17474338668,36776353278,5536059636),
(484851339,10621881813,22022969043,3264418380),
(20017611,655580319,1816306584,344773824)]
}
indices = ((0,1,2,3,4),(5,6,3,4),(7,8,4))
A,B = sp.symbols("a b")
def basis(x,n):
    return prod(x-k for k in range(n))/sp.Integer(factorial(n))
def disc(g):
    d,c,b,a = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
def summary(p):
    c = p.coeffs()
    return len(c), sum(1 for v in c if v < 0), min(c), p.coeff_monomial(1)

def pg_gamma(q):
    fac = [prod((q**i-1)//(q-1) for i in range(1,n+1)) for n in range(8)]
    beta = []
    for mask in range(64):
        ranks = [0]+[k+1 for k in range(6) if mask & (1<<k)]+[7]
        beta.append(fac[7]//prod(fac[y-x] for x,y in zip(ranks,ranks[1:])))
    for k in range(6):
        for m in range(64):
            if m & (1<<k):
                beta[m] -= beta[m^(1<<k)]
    return tuple(sum(beta[63^s] for s in range(32)
                     if s.bit_count()==k and not (s & (s<<1))) for k in range(4))

for q in (2,3):
    P = [sp.Poly(sum(rows[q][s][k]*basis(A-3,i)*basis(B-5,j)
                     for i,rr in enumerate(indices) for j,s in enumerate(rr)),
                 A,B,domain=sp.QQ) for k in range(4)]
    g00 = tuple(p.coeff_monomial(1) for p in P)
    assert g00 == pg_gamma(q) and g00[0] == q**21
    delta = disc(P)
    assert delta.coeff_monomial(1) == disc(g00)
    assert delta.eval({A:3,B:5}) == disc(rows[q][0])
    print("q =",q,"unextended gamma =",g00)
    print("Unshifted gamma (support, negatives, minimum nonzero coefficient, constant):",
          [summary(p) for p in P])
    print("Unshifted discriminant: bidegree",delta.degree_list(),"summary",summary(delta))
    if any(v < 0 for v in delta.coeffs()):
        print("Small-a edge discr summaries:",
              [(a,summary(sp.Poly(delta.as_expr().subs({A:a,B:B+5}),B)))
               for a in range(3)])
        print("Small-b edge discr summaries:",
              [(b,summary(sp.Poly(delta.as_expr().subs({A:A+3,B:b}),A)))
               for b in range(5)])
        print("Corner minimum:",min((delta.eval({A:a,B:b}),a,b)
                                    for a,b in product(range(3),range(5))))
```
