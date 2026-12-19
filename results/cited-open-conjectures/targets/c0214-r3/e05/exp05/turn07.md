```python
from fractions import Fraction as R
from itertools import combinations
from math import lcm
import sympy as sp

# Collapse the fixed-start partial fraction sum symbolically for arbitrary r,s.
N,r,e = sp.symbols("N r e")
s = r+e
ratio = (N-1+s)*(N-1-r)/((N-1)*(N-1+e))
assert sp.cancel((2*N+e+1)-(2*N+e-2)*ratio
                 -3-r*s*(1/(N-1)+1/(N-1+e))) == 0

# Check how the measured linear coefficient and threshold ratio change on
# every unit increment that stays inside the requested asymmetric grid.
tops = [(a,b,c,6,4,1) for c,b,a in combinations(range(8,19),3)]
cap = (18,17,16,6,4,1)
def ideals(p=()):
    if len(p)==len(cap):
        yield p
        return
    bound = min(cap[len(p)],max(0,p[-1]-1)) if p else cap[0]
    for x in range(bound+1):
        yield from ideals(p+(x,))
ss = list(ideals())
ix = {v:i for i,v in enumerate(ss)}
edges = [[] for _ in cap]
for i,v in enumerate(ss):
    for j,x in enumerate(v):
        if not x:
            break
        if j==5 or not v[j+1] or x-1>v[j+1]:
            edges[j].append((i,ix[v[:j]+(x-1,)+v[j+1:]]))

D = sum(cap)-3
den = lcm(*range(1,D+1))
h = [0]
for k in range(1,D+1):
    h.append(h[-1]+den//k)
def weights(mu, harmonic):
    v = [0]*len(ss)
    v[ix[mu+(0,)*(6-len(mu))]] = 1
    ans = dict.fromkeys(tops,0)
    for k in range(1,D+1):
        w = v.copy()
        for row in edges:
            for j,i in row:
                w[j] += w[i]
        v = [b-a for a,b in zip(v,w)]
        m = (-1)**(k-1)*(h[k] if harmonic else den//k)
        for t in tops:
            ans[t] += m*v[ix[t]]
    return {t:R(val,den) for t,val in ans.items()}
L,A = weights((3,),False), weights((2,1),True)
rho = {t:A[t]/(L[t]+A[t]) for t in tops}
for j in range(3):
    pairs = [(t,b) for t in tops
             if (b:=t[:j]+(t[j]+1,)+t[j+1:]) in L]
    def directions(f):
        return tuple(sum((f[b]>f[a])-(f[b]<f[a])==z for a,b in pairs)
                     for z in (-1,0,1))
    print("increment", "abc"[j], "edges",len(pairs),
          "decrease/equal/increase of [t]F",directions(L),
          "of Q'(-1)/threshold",directions(rho))
print("range of [t]F:",min((v,t) for t,v in L.items()),max((v,t) for t,v in L.items()))
```
