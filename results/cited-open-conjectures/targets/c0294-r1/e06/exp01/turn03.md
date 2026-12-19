```python
from fractions import Fraction as F
from math import comb, factorial
from itertools import combinations_with_replacement
from functools import lru_cache

def density(c):
    return F(3,8) if c==5 else (1-F(2*c,2**(c-1)))*(1-F(c-1,3*(c-3)))

def hbad(c,k):
    return ((c+1)*k+1)//4-1

# In the already audited range the extremal one-sided law is Bin(m,1/2).
pairs = []
for c in range(5,127):
    for k in range(2,(220 if c==5 else 126)//c+1):
        m = (c-1)*k
        if 2*c*k*sum(comb(m,j) for j in range(hbad(c,k)+1)) >= 2**m:
            pairs.append((c,k))
print("exact residual pairs by c:",{c:[k for d,k in pairs if d==c] for c in sorted({c for c,k in pairs})})

# Same anchor argument, removing path bins not needed to cover any anchor.
# For strong T, cuts of one Hamilton cycle suffice. Otherwise use one path
# per (first vertex in first SCC,last vertex in last SCC). SCC sizes are
# either 1 or >=3, and singleton SCCs may fill any unused positions.
def endpoint_bins(c):
    t = c-1
    return max([t]+[a*b for a in range(1,t) for b in range(1,t-a+1) if 2 not in (a,b)])

def ceil(x):
    return -((-x.numerator)//x.denominator)

# Find the *last* failure, not the first success; the floored bin test need
# not be monotone. Test only the right endpoints of constant-floor plateaux.
def threshold(c,k,B):
    a = density(c)/B
    base = F(k-1,B)/a**k
    R = int(base+F(k*(k+1),2)/a)+1
    r = R-1
    while r>=k:
        q = int(a*r)
        if B*k*comb(q,k) <= (k-1)*comb(r-1,k-1):
            assert r >= int(base)
            return r+1
        r = ceil(q/a)-1
    raise AssertionError("no failing r")

for label,getB in [('factorial',lambda c:factorial(c-1)),('endpoints',endpoint_bins)]:
    result = {(c,k):threshold(c,k,getB(c)) for c,k in pairs}
    print(label,"max(last failure+1,k) by class count:",
          {c:max((R,k) for (d,k),R in result.items() if d==c) for c in sorted({c for c,k in pairs})})
    print(label,"last failure+1 for (6,2), (7,2):",result[6,2],result[7,2])

# Independent cross-check of the path-bin improvement at c=6: explicitly
# determine which endpoint pairs can close a Hamilton path on each 5-
# vertex T. Verify a cover by <=5 endpoint pairs for all Hamiltonian
# extensions; singleton outneighbor extensions certify the worst case.
from itertools import permutations, combinations
t=5
edges=list(combinations(range(t),2))
perms=list(permutations(range(t)))
ext_seen = strong_count = 0
for mask in range(1<<len(edges)):
    out=[0]*t
    for bit,(i,j) in enumerate(edges):
        if (mask>>bit)&1: i,j=j,i
        out[i]|=1<<j
    paths=[p for p in perms if all(out[i]&(1<<j) for i,j in zip(p,p[1:]))]
    ends={(p[0],p[-1]) for p in paths}
    cyc=next((p for p in paths if out[p[-1]] & (1<<p[0])),None)
    if cyc:
        strong_count+=1
        selected={(cyc[j],cyc[j-1]) for j in range(t)}
    else:
        selected=ends
    assert selected<=ends and len(selected)<=5
    def closes(E,x):
        return any(((x>>u)&1) and not ((x>>v)&1) for u,v in E)
    for x in range(1<<t):
        good=closes(ends,x)
        assert closes(selected,x)==good
        ext_seen+=good
print("c=6 endpoint cover audit (T, extensions, strong T, Hamiltonian extensions):",
      1<<len(edges),1<<(len(edges)+t),strong_count,ext_seen)

# Resolve lexicographic versus ambient-order interpretations of "smallest".
# Scan every balanced root profile, exact two-sided hypergeometric tail.
def worst_root(c,r,k):
    n=(c-1)*k; h=hbad(c,k)
    fs=[[comb(d,j)*comb(r-d,k-j) for j in range(k+1)] for d in range(r+1)]
    worst=-1; witness=None
    for p in combinations_with_replacement(range(r+1),c-1):
        if 2*sum(p)!=(c-1)*r: continue
        v=[1]
        for d in p:
            w=[0]*(len(v)+k)
            for i,num in enumerate(v):
                for j,u in enumerate(fs[d]): w[i+j]+=num*u
            v=w
        mass=sum(v[:h+1])+sum(v[n-h:])
        if mass>worst: worst,witness=mass,p
    return F(c*k*worst,comb(r,k)**(c-1)),witness

for r in (4,6,8,10):
    rows=[(k,*worst_root(6,r,k)) for k in range(2,r-1)]
    print("c=6 r=",r,"(k, exact union bound, worst profile):",rows)
    if any(b>=1 for k,b,p in rows):
        break
```
