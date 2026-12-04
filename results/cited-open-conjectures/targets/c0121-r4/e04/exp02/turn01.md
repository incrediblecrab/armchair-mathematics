```python
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb
from fractions import Fraction
import sympy as sp

x = sp.symbols("a b c d e f")
T = [(0,3),(3,6),(0,6),(0,2),(3,5),(6,8)]
def edge(u,v):
    return tuple(sorted((u % 9, v % 9)))
p = {edge(i,i+1): sp.Integer(1) for i in range(9)}
p.update(zip(T,x))

# Compute the six factors directly from polygon Ptolemy, not from X,Y,Z.
for old,new in [((0,2),(1,3)), ((3,6),(0,4)), ((0,3),(1,4))]:
    for h in (0,3,6):
        o,n = (edge(u+h,v+h) for u,v in (old,new))
        u,v,w,z = sorted(o+n)
        p[n] = sp.cancel((p[u,v]*p[w,z] + p[u,z]*p[v,w])/p[o])

def terms(expr):
    out = {}
    for term in sp.Add.make_args(sp.expand(expr)):
        c,mon = term.as_coeff_Mul()
        assert c.is_Integer and c > 0
        pw = mon.as_powers_dict()
        out[tuple(int(pw[v]) for v in x)] = int(c)
    return out

factors = [terms(p[e]) for e in [(1,4),(4,7),(1,7),(1,3),(4,6),(0,7)]]
def multiply(f,g):
    out = defaultdict(int)
    for u,a in f.items():
        for v,b in g.items():
            out[tuple(i+j for i,j in zip(u,v))] += a*b
    return dict(out)

@lru_cache(None)
def kernel(r,s,t):
    g = {(0,0,0):1}
    for power,h in zip((r,s,t), (((1,0,0),(1,1,0)),
                                  ((0,1,0),(0,1,1)),
                                  ((0,0,1),(1,0,1)))):
        factor = {(0,0,0):1,h[0]:1,h[1]:1}
        for _ in range(power):
            g = multiply(g,factor)
    return g

def predicted(r,s,t,P,Q,R):
    result = {}
    for (i,j,k),v in kernel(r,s,t).items():
        for u,w,y in product(range(i+P+1),range(j+Q+1),range(k+R+1)):
            key = (u-r+j-k,w-s-i+k,y-t+i-j,-i-P,-j-Q,-k-R)
            result[key] = v*comb(i+P,u)*comb(j+Q,w)*comb(k+R,y)
    return result

cases = sorted(set(product((0,1), repeat=6)) | set(product((1,2), repeat=6)))
counts = [[0,0,0,0] for _ in range(2)]  # rows, nonsingletons, triples, equalities
best = [None,None]
ncoeff = 0
for params in cases:
    M = {(0,)*6:1}
    for h,power in zip(factors,params):
        for _ in range(power):
            M = multiply(M,h)
    expected = predicted(*params)
    if M != expected:
        bad = next(u for u in M.keys() | expected.keys() if M.get(u,0)!=expected.get(u,0))
        raise AssertionError(("coefficient formula", params,bad,M.get(bad,0),expected.get(bad,0)))
    ncoeff += len(M)
    for d in range(6):
        rows = defaultdict(list)
        for u,v in M.items():
            rows[u[:d]+u[d+1:]].append((u[d],v))
        group = int(d>=3)
        C = counts[group]
        C[0] += len(rows)
        for fixed,row in rows.items():
            row.sort()
            C[1] += len(row)>1
            if row[-1][0]-row[0][0]+1 != len(row):
                raise AssertionError(("gap",params,d,fixed,row))
            down = False
            for (_,a),(_,b) in zip(row,row[1:]):
                if down and b>a:
                    raise AssertionError(("not unimodal",params,d,fixed,row))
                down |= a>b
            for (_,a),(q,b),(_,c) in zip(row,row[1:],row[2:]):
                n,den = b*b,a*c
                if n<den:
                    raise AssertionError(("negative determinant",params,d,fixed,q,(a,b,c)))
                C[2] += 1
                C[3] += n==den
                prev = best[group]
                if prev is None or n*prev[1]<den*prev[0]:
                    best[group] = (n,den,params,str(x[d]),fixed[:d]+(q,)+fixed[d:],(a,b,c))

print("Ptolemy factor term counts:",list(map(len,factors)))
print("products:",len(cases),"nonzero coefficients compared:",ncoeff)
for label,C,h in zip(("central","ear"),counts,best):
    print(label,"[rows, nonsingletons, positive triples, equalities]:",C)
    print("minimum B^2/(AC), parameters, direction, midpoint, triple:",Fraction(h[0],h[1]),h[2:])

# Independently extract j=k=1 by multiplying the kernel modulo (Y^2,Z^2).
# P=m tests the near-threshold slice with all six factors actually present.
for m in (1,2,3,8,32):
    L = m*m
    r,t = 2*m-1,m
    s = r*t
    g = {(0,0,0):1}
    for power,h in zip((r,s,t),(((1,0,0),(1,1,0)),((0,1,0),(0,1,1)),((0,0,1),(1,0,1)))):
        for _ in range(power):
            nxt = g.copy()
            for (i,j,k),v in g.items():
                for di,dj,dk in h:
                    if j+dj<=1 and k+dk<=1:
                        u = (i+di,j+dj,k+dk)
                        nxt[u] = nxt.get(u,0)+v
            g = nxt
    P,Q,R = m,2*L-1,2*L-1
    A,B,C = -r,L-m-s+1,L+m-t-1
    def choose(n,k):
        return comb(n,k) if 0<=k<=n else 0
    row = [g.get((i,1,1),0)*choose(i+P,A+r)*choose(1+Q,B+s+i-1)
           *choose(1+R,C+t-i+1) for i in range(r+t+1)]
    assert row == [s*(t+1)*choose(2*m,i)*choose(2*L,L+i-m)**2 for i in range(r+t+1)]
    a,b,c = row[m-1:m+2]
    ratio = Fraction(b*b,a*c)
    assert ratio == Fraction(m+1,m)**2 * Fraction(L+1,L)**4
    print("m:",m,"P:",P,"central ratio:",ratio,"triple:",(a,b,c) if m<=3 else "omitted")
```
