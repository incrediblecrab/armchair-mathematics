```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
import sympy as sp

# Count flags before doing either inversion. A term records the quotient flag,
# the graph-map exponent, and the eligibility conditions on the central flag.
terms = [Counter() for _ in range(16)]
ranks = [[(d, r-d) for d in range(3) if 0 <= r-d <= 3] for r in range(6)]
for mask in range(16):
    rs = [0] + [i for i in range(1,5) if mask >> (i-1) & 1] + [5]
    for chain in product(*(ranks[i] for i in rs)):
        edges = list(zip(chain, chain[1:]))
        if any(d > D or t > T for (d,t),(D,T) in edges):
            continue
        e = sum((D-d)*t for (d,t),(D,T) in edges)
        ts = {t for d,t in chain}
        j = int(1 in ts) + 2*int(2 in ts)
        central = 1 if (1,0) in chain else 2 if any(d == 1 for d,t in chain) else 0
        terms[mask][j,e,central,(2,0) in chain] += 1

def flagrows(q,y,hasK):
    rows = []
    for counter in terms:
        a = [0]*4
        for (j,e,c,needsK),v in counter.items():
            if not needsK or hasK:
                a[j] += v*q**e*(1,y,q+1)[c]
        rows.append(a)
    return rows

def wrows(rows):
    # Expanding every Möbius factor as an alternating strict-chain sum:
    # W_S = sum_{T containing S} (-1)^|T| f_T in rank five.
    return [[sum((-1)**m.bit_count()*rows[m][j] for m in range(16) if m&s == s)
             for j in range(4)] for s in (0,1,2,4,5)]

def dot(a,b):
    return sum(i*j for i,j in zip(a,b))

def profile(w,n,l,I):
    A,W1,W2,W3,W13 = [dot(row,(1,n,l,I)) for row in w]
    B,C = W1+W2+W3-3*A,W13-W1-W3+A
    return (A,W1,W2,W3,W13),(A,B,C),B*B-4*A*C,W1*W3-A*W13

def directH(rows,n,l,I):
    # H=L^{-1}Z. Group by internal ranks, combining the two possibilities
    # for the last step (in L^{-1}, or in Z).
    x = sp.Symbol("x")
    H = 0
    for m,row in enumerate(rows):
        rs = [0]+[i for i in range(1,5) if m>>(i-1)&1]+[5]
        gaps = [b-a for a,b in zip(rs,rs[1:])]
        weight = sum(x**j for j in range(gaps[-1]))
        for d in gaps[:-1]:
            weight *= sum(x**j for j in range(d+1))
        H += (-1)**m.bit_count()*dot(row,(1,n,l,I))*weight
    return sp.Poly(H,x).all_coeffs()

rows = flagrows(2,3,True)
baseline = profile(wrows(rows),7,7,21)
assert baseline[:3] == ((1024,1984,2480,2480,4340),(1024,3872,900),11305984)
A,B,C = baseline[1]
assert directH(rows,7,7,21) == [A,4*A+B,6*A+2*B+C,4*A+B,A]
print("PG(4,2): W, gamma, discriminant, flag gap =", baseline, flush=True)

q,y = sp.symbols("q y")
for name,Y,hasK in [("y>=2",y,True),("y=1",1,False),("y=0",0,False)]:
    w = wrows(flagrows(q,Y,hasK))
    a,b,c,d,e = map(sp.Matrix,w)
    print(name, "coefficient rows in basis (1,n-1,L-1,I-n-L+1):")
    for label,row in zip(("A","W1-A","W2-A","W3-A","C"),
                         (a,b-a,c-a,d-a,e-b-d+a)):
        i,j,k,h = row
        print(label,[sp.factor(v) for v in (i+j+k+h,j+h,k+h,h)])

stats = {}
def test(family,tag,w,n,l,I):
    W,(A,B,C),delta,gap = profile(w,n,l,I)
    R = Fraction(B*B,4*A*C) if C else None
    F = Fraction(W[1]*W[3],W[0]*W[4])
    if family not in stats:
        stats[family] = [0,0,0,None,None]
    s = stats[family]
    s[0] += 1
    s[1] += delta < 0
    s[2] += gap <= 0
    obj = (tag,(n,l,I),(A,B,C),delta,gap)
    if R is not None and (s[3] is None or R < s[3][0]):
        s[3] = (R,obj)
    if s[4] is None or F < s[4][0]:
        s[4] = (F,obj)

for q in (2,3,4,5,7,8,9,11,13,16,25,27,32,49,64,81,121):
    for y in range(q+2):
        w = wrows(flagrows(q,y,y>=2))
        for t in range(1,q+1):
            # Full infinity line plus t points of the affine parabola (a,a^2).
            l = 1+t*(q+1)-comb(t,2)
            test("line+parabola",(q,y,t),w,q+1+t,l,q+1+l-1+t*(q+1))
        for t in range(3,q+2):
            # t points on a nonsingular conic.
            l = comb(t,2)
            test("arc",(q,y,t),w,t,l,2*l)
        for s in (2,3,4,5,7,8,9,11):
            a = s
            while a < q:
                a *= s
            if a != q or s == q:
                continue
            # PG(2,s) plus t external points on one extended subplane line.
            N = s*s+s+1
            for t in range(q-s+1):
                test("enlarged subplane",(q,y,s,t),w,N+t,N+t*s*s,
                     N*(s+1)+t*(1+2*s*s))
for family,s in stats.items():
    print(family, "cases, negative discriminants, nonpositive flag gaps:",s[:3])
    print("minimum B^2/(4AC):",s[3])
    print("minimum W1 W3/(A W13):",s[4])
```
