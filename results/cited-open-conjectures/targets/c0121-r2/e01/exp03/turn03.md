```python
from math import comb
from functools import lru_cache
from collections import Counter
import sympy as sp

def b(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def mul1z(p, n):
    for _ in range(n):
        p = [a+c for a,c in zip(p+[0], [0]+p)]
    while len(p)>1 and not p[-1]:
        p.pop()
    return p

# Check a derivative identity coefficient by coefficient, including divisions:
# (1+z)^(u-A-v) S(z) = D^d(z^A P_v(z))/d!, d=A+B-u,
# P_v(z)=[t^v](1+t)^C(1+z+t)^B.
# P_v(z)=z^(B+C-v) (D^v(s^C(s+1)^B)/v!)(1/z).
# Both derivatives are of real-rooted polynomials.
N = 7
checked = neg = 0
for A in range(N+1):
    for B in range(N+1):
        for C in range(N+1):
            for u in range(A+B+1):
                d = A+B-u
                for v in range(B+C+1):
                    s = [0]*(A+C+1)
                    for i in range(max(0,u-B), min(A,u)+1):
                        for j in range(max(0,v-u+i),min(C,v)+1):
                            wt = b(A,i)*b(B,u-i)*b(u-i,v-j)*b(C,j)
                            for k in range(A-i+j+1):
                                s[i+k] += wt*b(A-i+j,k)
                    g = [0]*(u+1)
                    for k in range(max(0,d-A),B+1):
                        g[A+k-d] = b(A+k,d)*b(B,k)*b(B+C-k,v)
                    e = A+v-u
                    assert mul1z(s,max(0,-e)) == mul1z(g,max(0,e)), (A,B,C,u,v)
                    checked += 1
                    neg += e<0
print("exact derivative identities checked (including zero rows):",checked,
      "with division by a positive power of 1+z:",neg)

# Independent Laurent check: generate the five arcs by polygon flips, not S.
def edge(i,j):
    return tuple(sorted((i%9,j%9)))

vars = sp.symbols("x0:3 y0:3")
p = {edge(i,i+1):sp.Integer(1) for i in range(9)}
p.update(dict(zip([edge(0,3),edge(3,6),edge(6,0),
                   edge(0,2),edge(3,5),edge(6,8)],vars)))
arcs = [edge(1,4),edge(4,7),edge(7,1),edge(4,6),edge(7,0)]
while not all(k in p for k in arcs):
    initial = len(p)
    for a in range(9):
        for c in range(a+2,9):
            if (a,c) in p:
                continue
            for i in range(a+1,c):
                for j in list(range(c+1,9))+list(range(a)):
                    keys = [edge(i,j),edge(a,i),edge(c,j),edge(a,j),edge(i,c)]
                    if all(k in p for k in keys):
                        den,l,r,s,t = (p[k] for k in keys)
                        p[a,c] = sp.cancel((l*r+s*t)/den)
                        break
                if (a,c) in p:
                    break
    assert len(p)>initial

def terms(expr):
    out = Counter()
    for term in sp.Add.make_args(sp.expand(expr)):
        c,m = term.as_coeff_Mul()
        powers = m.as_powers_dict()
        out[tuple(int(powers[x]) for x in vars)] += int(c)
    return list(out.items())

A,B,C,u,v,h,L = 2,4,2,5,1,2,3
factors = [f for k,n in zip(arcs,(A,B,C,2*L-u,2*L-v)) for f in [terms(p[k])]*n]
zero = (0,)*6
bounds = [(zero,zero)]
for f in reversed(factors):
    lo,hi = bounds[-1]
    cols = list(zip(*(e for e,w in f)))
    bounds.append((tuple(a+min(col) for a,col in zip(lo,cols)),
                   tuple(a+max(col) for a,col in zip(hi,cols))))
bounds.reverse()

@lru_cache(None)
def coeff(i,e):
    lo,hi = bounds[i]
    if not all(a<=x<=b for a,x,b in zip(lo,e,hi)):
        return 0
    if i == len(factors):
        return 1
    return sum(w*coeff(i+1,tuple(a-b for a,b in zip(e,k))) for k,w in factors[i])

fixed = (-A+u-v,L-B+v-h,L-C+h-u)
row = [coeff(0,fixed+(-q,-2*L,-2*L)) for q in range(A+C+1)]
assert row == [0,2700,14400,2700,0]
print("Ptolemy check:", (A,B,C,u,v,h,L), "x exponents", fixed,
      "y1,y2 exponents",(-2*L,-2*L),"q=0..4 actual coefficients",row)
```
