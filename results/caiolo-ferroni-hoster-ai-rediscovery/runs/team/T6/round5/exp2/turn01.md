```python
from functools import cache
from fractions import Fraction
from math import comb
from collections import Counter, defaultdict
import sympy as sp

@cache
def gaussian(n, k, q):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1, q) + q**k * gaussian(n-1, k, q)

def cone_table(p, Q, R=10):
    F = {(0, 0): (1,)}
    result = {}
    for r in range(1, R+1):
        for j in range(r+1):
            k = r-j
            f, correction = [0]*(r+1), [0]*(r+1)
            for i in range(j+1):
                for h in range(k+1):
                    d = r-i-h
                    if d == 0:
                        continue
                    w = (-1)**d * gaussian(j,i,Q) * gaussian(k,h,p) * Q**((j-i)*h)
                    for m, v in enumerate(F[i,h]):
                        z = v*w
                        correction[m+d] += z
                        for e in range(d+1):
                            f[m+e] -= z
            F[j,k] = tuple(f)
            H = [u+v for u,v in zip(f, correction)]
            assert H.pop() == 0 and H == H[::-1]
            assert H[0] == Q**(comb(j,2)+j*k) * p**comb(k,2)
            D = r-1
            g = []
            for n in range(D//2+1):
                g.append(H[n]-sum(v*comb(D-2*l,n-l) for l,v in enumerate(g)))
            result[j,k] = (tuple(H), tuple(g))
    return result

t = sp.Symbol('t')
def variations(signs):
    s = [v for v in signs if v]
    return sum(a != b for a,b in zip(s,s[1:]))

def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
    sf = P.sqf_part()
    chain = sf.sturm()
    neginf = [int(sp.sign(q.LC()))*(-1)**q.degree() for q in chain]
    zero = [int(sp.sign(q.TC())) for q in chain]
    posinf = [int(sp.sign(q.LC())) for q in chain]
    v = tuple(variations(s) for s in (neginf,zero,posinf))
    return sf.degree(), v[0]-v[1], v[1]-v[2], v

counts, outcomes = Counter(), Counter()
quad = defaultdict(list)
for p in (2,3,5):
    for s in range(1,9):
        Q = p**s
        tab = cone_table(p,Q)
        for r in range(5,11):
            for a in range(1,r-1):
                b = r-a
                H,g = tab[a,b]
                if Q == p:
                    assert (H,g) == tab[0,r]
                sd,nneg,npos,v = sturm(g)
                counts[r] += 1
                outcomes[r,sd,nneg,npos] += 1
                if nneg != sd or sd != (r-1)//2 or min(g) <= 0:
                    print("EXCEPTION", (a,b,p,s,Q), "H", H, "gamma",g,
                          "sf_degree,neg,pos,variations", (sd,nneg,npos,v), flush=True)
                if r <= 6:
                    A,B,C = g
                    quad[a,b,p].append((Fraction(4*A*C,B*B),s,H,g))

print("counts:", sorted(counts.items()))
print("outcomes (rank,squarefree_degree,negative_count,positive_count):", sorted(outcomes.items()))
for r in (5,6):
    rows = [(rec[0],key,rec[1],rec[2],rec[3])
            for key,vals in quad.items() if sum(key[:2]) == r for rec in vals]
    best = max(v[0] for v in rows)
    print("rank",r,"max ratio",best, float(best))
    for ratio,key,s,H,g in rows:
        if ratio == best:
            print("  maximizer (a,b,p),s:",key,s,"H:",H,"Gamma:",g,
                  "Delta:",g[1]**2-4*g[0]*g[2])
    for key,vals in sorted(quad.items()):
        if sum(key[:2]) == r:
            ratios = [z[0] for z in vals]
            print(key,"s=1..8 adjacent trends",
                  ''.join('+' if u<v else '-' if u>v else '=' for u,v in zip(ratios,ratios[1:])),
                  "argmax_s",[z[1] for z in vals if z[0] == max(ratios)])
```
