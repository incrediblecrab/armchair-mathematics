```python
from math import comb
from functools import cache
from fractions import Fraction
from itertools import product

# A coarse flat (b,i,j) records the common tip bit and two support sizes.
# For b=1, size 3 denotes the local top, not a choice of three spokes.
bottom, top = (0,0,0), (1,3,3)
proper = [v for v in product(range(2), range(4), range(4))
          if v not in (bottom, top, (1,0,0))]
above = {v: [w for w in proper if v != w and all(x <= y for x,y in zip(v,w))]
         for v in [bottom]+proper}

def small(k):
    return comb(2,k) if 0 <= k <= 2 else 0

@cache
def local(word):
    # Coefficients in binom(s-2,i)*(A-4)^a for this local support word.
    k = d = 0
    m = 1
    for bit,u in word:
        if (bit,u) == (1,3):
            break
        m *= comb(u,k)
        k = u
        if not bit:
            d = u
    if not k:
        return [((0,0),1)]
    # For a fixed final k-support, m orders of recruitment into blocks;
    # if it contains the long spoke, precisely m*d/k single it.
    assert (m*d) % k == 0
    singled = m*d//k
    V = singled * 2**max(d-1,0)
    U = (m-singled) * 2**d
    terms = []
    for i in range(4):
        c = m*2**d*small(k-i) + (U+4*V)*small(k-1-i)
        e = V*small(k-1-i)
        if c: terms.append(((i,0),c))
        if e: terms.append(((i,1),e))
    return terms

@cache
def weight(ranks):
    # Props. 4.6-4.7: for a chain of m interior ranks, its H* weight
    # at rank 7 is (-1)^m times [d_last]_x times prod [d_i+1]_x.
    rr = (0,)+ranks+(7,)
    h = [(-1)**len(ranks),0,0,0]
    for i,(a,b) in enumerate(zip(rr,rr[1:])):
        deg = b-a-int(i==len(ranks))
        h = [sum(h[max(0,j-deg):j+1]) for j in range(4)]
    g0 = h[0]
    g1 = h[1]-6*g0
    g2 = h[2]-15*g0-4*g1
    g3 = h[3]-20*g0-6*g1-2*g2
    return (g0,g1,g2,g3)

coef = {}
def visit(path):
    L = local(tuple((b,i) for b,i,j in path))
    R = local(tuple((b,j) for b,i,j in path))
    w = weight(tuple(map(sum,path[1:])))
    for u,n in L:
        for v,m in R:
            c = coef.setdefault((u,v),[0]*4)
            for k in range(4):
                c[k] += n*m*w[k]
    return 1+sum(visit(path+(nxt,)) for nxt in above[path[-1]])
print("coarse proper-rank flags, including empty:", visit((bottom,)))
assert len(coef)==49
assert all(c==coef[v,u] for (u,v),c in coef.items())
def evaluate(s,t,A,B):
    return tuple(sum(c[k]*comb(s-2,i)*comb(t-2,j)*(A-4)**a*(B-4)**b
                     for ((i,a),(j,b)),c in coef.items()) for k in range(4))
g = evaluate(2,3,4,4)
assert g == (893,53528,227365,63263)
def H(g):
    return [sum(c*comb(6-2*k,j-k) for k,c in enumerate(g) if 0<=j-k<=6-2*k)
            for j in range(7)]
print("s=2,t=3,A=B=4: H* ascending", H(g))
print("independent coefficient extrema:", [(min(q),max(q)) for q in zip(*coef.values())])
for v in [4,3,2,1,Fraction(1,2),Fraction(1,3),Fraction(1,4),Fraction(1,5),
          Fraction(1,8),Fraction(1,32),Fraction(1,48),Fraction(1,64),Fraction(1,128),0]:
    p,q = v.numerator,v.denominator
    vals = [sum(y*(-p)**k*q**(3-k) for k,y in enumerate(c)) for c in coef.values()]
    print("q^3 G(-p/q) coefficient range at p/q =",str(v),min(vals),max(vals))
```
