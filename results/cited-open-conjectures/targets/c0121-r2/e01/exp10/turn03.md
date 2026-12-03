```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb
from fractions import Fraction

# Independent expansion by crossing an initial diagonal and applying (2.3).
# Balanced base 64 packs the nine exponents; no exponent reaches 32 here.
B = 64
E = [B**i for i in range(9)]
def edge(a, b):
    return tuple(sorted((a % 12, b % 12)))

T = {edge(4*i, 4*i+j): E[3*k+i]
     for k,j in enumerate((4,2,3)) for i in range(3)}
def mul(p, q):
    out = Counter()
    for a,c in p.items():
        for b,d in q.items():
            out[a+b] += c*d
    return out

@cache
def pt(ab):
    a,b = ab
    if b-a in (1,11):
        return {0: 1}
    if ab in T:
        return {T[ab]: 1}
    for (c,d), den in T.items():
        if a<c<b<d or c<a<d<b:
            num = mul(pt(edge(a,c)), pt(edge(b,d)))
            num.update(mul(pt(edge(a,d)), pt(edge(b,c))))
            return {k-den: v for k,v in num.items()}
    raise AssertionError(ab)

Y = [pt(edge(4*i+1,4*i+5)) for i in range(3)]
print("Ptolemy terms and mass per rotated diagonal:",
      [(len(y),sum(y.values())) for y in Y])

def fiber(m):
    h = {(0,0,0): 1}
    for i,n in enumerate(m):
        for _ in range(n):
            new = Counter(h)
            for d,c in h.items():
                e = list(d)
                e[i] += 1
                new[tuple(e)] += c
                e[(i+1)%3] += 1
                new[tuple(e)] += c
            h = new
    out = Counter()
    for d,c in h.items():
        base = sum((d[(i-2)%3]-d[(i-1)%3]-m[i])*E[i] for i in range(3))
        choices = [
            [(s*(E[i]-E[i+3])+(k-d[i])*E[i+6], comb(d[i],s)*comb(s,k))
             for s in range(d[i]+1) for k in range(s+1)] for i in range(3)]
        for (u,l),(v,r),(w,t) in product(*choices):
            out[base+u+v+w] += c*l*r*t
    return out

def digit(z,e):
    return ((z + 32*e + (e-1)//2)//e) % B - 32

def check(p,m):
    # The sum of x and u exponents is fixed, so those six slices are singletons.
    assert all(sum(digit(z,e) for e in E[:6]) == -sum(m) for z in p)
    lines = triples = gaps = defects = 0
    best = None
    for j in range(3):
        e = E[j+6]
        starts = set()
        for z,c in p.items():
            left = p.get(z-e,0)
            if not left:
                key = z-digit(z,e)*e
                gaps += key in starts
                starts.add(key)
            right = p.get(z+e,0)
            if left and right:
                triples += 1
                sq, cross = c*c,left*right
                defects += sq < cross
                if best is None or sq*best[1] < best[0]*cross:
                    best = sq,cross,j,z,(left,c,right)
        lines += len(starts)
    assert not gaps and not defects
    sq,cross,j,z,triple = best
    print("m",m,"Laurent terms",len(p),"nonzero v-slices",lines,
          "interior triples",triples,"gaps",gaps,"defects",defects,
          "min ratio",Fraction(sq,cross),"direction v"+str(j),
          "central (a,-s,b)",tuple(digit(z,e) for e in E),"triple",triple)

for m in [(1,1,1),(1,3,2),(1,1,7),(2,3,5)]:
    p = {0:1}
    for i,n in enumerate(m):
        for _ in range(n):
            p = mul(p,Y[i])
    assert sum(p.values()) == 13**sum(m)
    assert p == fiber(m)
    check(p,m)
    if m == (2,3,5):
        seq = []
        for b0 in range(-7,1):
            exps = (-1,0,-2,-1,-3,-3,b0,-2,-2)
            seq.append(p.get(sum(v*e for v,e in zip(exps,E)),0))
        print("Ptolemy collision slice at b0=-7..0:",seq)
```
