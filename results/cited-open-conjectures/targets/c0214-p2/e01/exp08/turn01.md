```python
from math import comb, factorial, prod
from fractions import Fraction
from itertools import combinations_with_replacement

# y_a = z_{5-a} + a-1, so 0 <= y_1 < ... < y_4 <= t+2.
def free_sum(p, q, t, left, right):
    M = t + 2
    s0 = s1 = s2 = s3 = 0
    a = b = c = d = e = f = 0
    for x in range(M + 1):
        w = left[M-x] * right[x]
        xx = x*x
        a += w*(x*s0 - s1)
        b += w*(xx*s0 - s2)
        c += w*(xx*x*s0 - s3)
        d += w*x*(x*s1 - s2)
        e += w*x*(xx*s1 - s3)
        f += w*xx*(x*s2 - s3)
        s0 += w
        s1 += w*x
        s2 += w*xx
        s3 += w*xx*x
    # Pfaffian minor summation: each increasing quadruple contributes
    # its Vandermonde determinant times its four one-particle weights.
    return a*f - b*e + c*d

def mul_linear(poly, c):
    return [c*poly[0]] + [poly[i-1]+c*poly[i] for i in range(1,len(poly))] + [poly[-1]]

def compute(p, q):
    D = 4*(p+q) + 10  # four weights, Vandermonde degree six, four sums
    left = [comb(i+p,p) for i in range(D+5)]
    right = [comb(i+q,q) for i in range(D+5)]
    vals = [free_sum(p,q,t,left,right) for t in range(D+2)]
    diffs = []
    row = vals
    for k in range(D+1):
        diffs.append(row[0])
        row = [v-u for u,v in zip(row,row[1:])]
    assert row == [0] and vals[0] == 0
    poly = [diffs[D]]
    scale = 1
    for k in reversed(range(D)):
        scale *= k+1
        poly = mul_linear(poly,-k)
        poly[0] += scale*diffs[k]
    assert scale == factorial(D) and sum(poly) == vals[1]*scale
    free_negative = [i for i,v in enumerate(poly) if v<0]
    den = vals[1]*scale
    for i in range(1,p+1):
        for j in range(1,q+1):
            # Weyl factors for a fixed T and a fixed 0; normalize at t=1.
            h = i+j+2
            poly = mul_linear(poly,h)
            den *= h+1
    assert len(poly)-1 == (p+4)*(q+4)-6
    assert poly[0] == 0 and sum(poly) == den
    return poly, den, free_negative

def direct(p,q,t):
    states = {():1}
    for j in range(p+1,p+q+5):
        h = min(p+4,j)
        states = {v:sum(n for u,n in states.items() if all(a<=b for a,b in zip(u,v)))
                  for v in combinations_with_replacement(range(t),h)}
    return sum(states.values())

pairs = [(p,q) for q in range(2,16) for p in range(1,q)]
pairs += [(1,24),(2,24),(8,24),(16,24),(23,24),(1,40),(4,40),(16,40)]
smallest = None
free_hits = []
for k,(p,q) in enumerate(pairs,1):
    P, den, neg_free = compute(p,q)
    linear = Fraction(P[1],den)
    if (p,q) == (1,2):
        for t in range(1,5):
            n = direct(p,q,t)
            assert sum(v*t**i for i,v in enumerate(P)) == den*n
            print("direct",p,q,t,n)
    bad = [i for i,v in enumerate(P) if v<0]
    if bad:
        i = bad[0]
        print("COUNTEREXAMPLE",p,q,"degree",len(P)-1,"power",i,"coefficient",Fraction(P[i],den),flush=True)
        break
    if neg_free:
        free_hits.append((p,q,neg_free[0]))
    smallest = min(smallest or (linear,p,q),(linear,p,q))
    if (p,q) in [(1,2),(1,5),(2,5),(4,5),(1,10),(9,10),(14,15)] or q>15:
        print("p,q,degree,linear,zero powers:",p,q,len(P)-1,linear,[i for i,v in enumerate(P) if not v],flush=True)
else:
    print("All coefficients nonnegative for",len(pairs),"pairs.")
print("Minimum linear coefficient and pair:",smallest)
print("Free-factor negative hits:",len(free_hits),free_hits[:10])
```
