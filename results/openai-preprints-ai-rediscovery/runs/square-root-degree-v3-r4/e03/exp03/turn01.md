```python
from itertools import combinations
from math import comb
from fractions import Fraction
import sympy as sp

edges = list(combinations(range(6), 2))
N = 1 << 15
full = N - 1
spokes = sum(1 << i for i,e in enumerate(edges) if 0 in e)
rim = sum(1 << edges.index(tuple(sorted((1+i,1+(i+1)%5)))) for i in range(5))
moves = []
for k in range(1,5):
    p = list(range(6))
    p[k],p[k+1] = p[k+1],p[k]
    bits = [1 << edges.index(tuple(sorted((p[i],p[j])))) for i,j in edges]
    m = [0]*N
    for x in range(1,N):
        b = x & -x
        m[x] = m[x-b] | bits[b.bit_length()-1]
    moves.append(m)
oid = [-1]*N
orbs = []
for x in range(N):
    if oid[x] >= 0: continue
    a = len(orbs)
    orb = [x]
    oid[x] = a
    for y in orb:
        for m in moves:
            z = m[y]
            if oid[z] < 0:
                oid[z] = a
                orb.append(z)
    orbs.append(orb)
shell = [[a for a,o in enumerate(orbs) if o[0].bit_count()==k] for k in range(8)]
print("orbits by lower shell:", list(map(len,shell)))

def H(j,d):
    return sum((-1)**i * comb(d,i)*comb(15-d,j-i)
               for i in range(min(j,d)+1) if j-i<=15-d)
M = sp.Matrix([[H(j,d) for d in (1,3,5,7)] for j in range(8)])
A = M[:4,:].inv()
D = int(sp.ilcm(*(x.q for x in A)))
Aint = [[int(D*x) for x in A.row(i)] for i in range(4)]
B = M[4:,:]*A
Bint = [[int(D*x) for x in B.row(i)] for i in range(4)]
assert sp.Matrix(Bint)==D*B

for u in [-1,1]:
    fixed = {oid[0]:u, oid[spokes]:-u, oid[rim]:u}
    opts = []
    for layer in shell:
        vals={0}
        for a in layer:
            sg = [fixed[a]] if a in fixed else [-1,1]
            vals={v+s*len(orbs[a]) for v in vals for s in sg}
        opts.append(vals)
    profiles=[]
    for h1 in sorted(opts[1]):
        for h2 in sorted(opts[2]):
            for h3 in sorted(opts[3]):
                v=(u,h1,h2,h3)
                t=sum(x*y for x,y in zip(Aint[0],v))
                if t<=0 or t*t<=7*D*D: continue
                tail=[sum(x*y for x,y in zip(row,v)) for row in Bint]
                if all(z%D==0 and z//D in opt for z,opt in zip(tail,opts[4:])):
                    profiles.append((Fraction(t,D),v+tuple(z//D for z in tail)))
    print("f(empty)",u,"attainable shell-sum counts",list(map(len,opts)),
          "target profiles",len(profiles))
    for p in sorted(profiles,reverse=True)[:30]: print(p)
```
