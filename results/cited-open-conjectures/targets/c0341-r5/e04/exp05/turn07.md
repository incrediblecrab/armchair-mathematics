```python
from itertools import combinations, permutations, product
from functools import reduce, lru_cache
from collections import Counter
from fractions import Fraction
from math import gcd, lcm

# Independently verify the local lemma used in the sharp all-depth induction.
# Use the unbounded budget cone: only its extreme rays need checking.
# For finite rays, construct actual four branch sets from integer cell counts.
E = list(combinations(range(4), 2))
autom = [[E.index(tuple(sorted((s[u],s[v])))) for u,v in E]
         for s in permutations(range(4))]
cycles = {tuple(sorted(E.index(tuple(sorted((s[i-1],s[i])))) for i in range(r)))
          for r in (3,4) for s in permutations(range(4),r)}
atoms = list(product((0,1), repeat=4))

def prim(x):
    g = reduce(gcd,x)
    return tuple(v//g for v in x)

def rays(b):
    # Coordinates (mass, delta, six budgets). Start with nonnegative
    # mass-3*delta, delta, and the six slacks L_e-b_e*delta.
    gens = [(1,0,*([0]*6)), (3,1,*b)]
    gens += [(0,0,*(int(i==j) for j in range(6))) for i in range(6)]
    V = {x:255^(1<<i) for i,x in enumerate(gens)}
    rows = [(-1,0,*(int(i in c) for i in range(6)))
            for c in sorted(cycles) if sum(b[i] for i in c)%2]
    s = next((s for s in atoms if all(p==(1^s[u]^s[v]) for (u,v),p in zip(E,b))),None)
    if s is not None:
        rows.append((-2,-abs(2-sum(s)),1,1,1,1,1,1))
    for j,row in enumerate(rows,8):
        v = list(V)
        m = list(V.values())
        w = [sum(a*h for a,h in zip(row,x)) for x in v]
        W = {x:m[i]|((1<<j) if w[i]==0 else 0) for i,x in enumerate(v) if w[i]>=0}
        for i in range(len(v)):
            if w[i]<=0: continue
            for h in range(len(v)):
                if w[h]>=0: continue
                common = m[i]&m[h]
                if sum((a&common)==common for a in m)!=2: continue
                x = prim(tuple(w[i]*a-w[h]*z for a,z in zip(v[h],v[i])))
                W[x] = common|(1<<j)
        V = W
    assert {x for x in V if x[0]==0}==set(gens[2:])
    return [x for x in V if x[0]]

@lru_cache(None)
def profiles(n,m,c):
    cap = (c,m-c,m-c,n-2*m+c)  # input cells 11,10,01,00
    H = []
    for a,h,j in product(*(range(v+1) for v in cap[:3])):
        tail=m-a-h-j
        if 0<=tail<=cap[-1]:
            H.append((a+h,a+j,(a,h,j,tail)))
    return cap,H

def witness(b,x,n):
    den,d,*L = x
    if n*(den-d)%(2*den): return None
    m = n*(den-d)//(2*den)
    allowed = [{c for c in range(m+1)
                if den*((n-2*(m-c)) if p else 2*(m-c))<=n*h}
               for p,h in zip(b,L)]
    if not all(allowed): return None
    for c in allowed[0]:
        cap,H = profiles(n,m,c)
        Y = [y for a,h,y in H if a in allowed[1] and h in allowed[3]]
        Z = [z for a,h,z in H if a in allowed[2] and h in allowed[4]]
        for y,z in product(Y,Z):
            lo = [max(0,f+g-h) for f,g,h in zip(y,z,cap)]
            hi = [min(f,g) for f,g in zip(y,z)]
            target = max(sum(lo),min(allowed[5]))
            if target>min(sum(hi),max(allowed[5])): continue
            gap = target-sum(lo)
            mass = {}
            for cell,low,high,f,g,h in zip(((1,1),(1,0),(0,1),(0,0)),lo,hi,y,z,cap):
                add = min(gap,high-low)
                gap -= add
                both = low+add
                for st,size in zip(((1,1),(1,0),(0,1),(0,0)),(both,f-both,g-both,h-f-g+both)):
                    mass[cell+st] = size
            assert gap==0
            return [mass[a] for a in atoms]
    return None

totals=Counter()
for b in product((0,1),repeat=6):
    if b!=min(tuple(b[i] for i in p) for p in autom): continue
    pts=rays(b)
    local=Counter()
    for x in pts:
        den,d,*L=x
        weights=None
        for n in range(1,25):
            weights=witness(b,x,n)
            if weights is not None: break
        if weights is None:
            # Fallback for a ray requiring a larger palette: reconstruct then
            # verify an integer atom law; never use solver status as a certificate.
            import numpy as np
            from scipy.optimize import linprog
            eq=np.array([[1]*16,*zip(*atoms)])
            ub=np.array([[a[u]^a[v]^p for a in atoms] for (u,v),p in zip(E,b)])
            res=linprog(np.zeros(16),A_eq=eq,b_eq=[2*den]+[den-d]*4,
                        A_ub=ub,b_ub=2*np.array(L),bounds=(0,None),method="highs")
            assert res.success,(b,x)
            f=[Fraction(float(z)).limit_denominator(10000) for z in res.x]
            mul=lcm(*(z.denominator for z in f))
            weights=[int(z*mul) for z in f]
            n=sum(weights)
        assert min(weights)>=0 and sum(weights)==n
        assert all(2*den*sum(w*a[i] for w,a in zip(weights,atoms))==n*(den-d)
                   for i in range(4))
        assert all(den*sum(w*(a[u]^a[v]^p) for w,a in zip(weights,atoms))<=n*h
                   for (u,v),p,h in zip(E,b,L))
        local[(str(Fraction(d,den)),n)]+=1
    totals.update(local)
    print("signing",''.join(map(str,b)),"finite rays",len(pts),
          "(delta/mass,palette):count",sorted(local.items()),flush=True)
print("independent local certificates",sum(totals.values()),sorted(totals.items()))
```
