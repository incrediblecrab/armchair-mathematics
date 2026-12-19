```python
import os, tempfile, time
root = tempfile.mkdtemp(prefix="subdivision_lp_")
source = r'''
from itertools import permutations
from functools import reduce, lru_cache
from fractions import Fraction as F
from math import gcd, lcm
import numpy as np
from scipy.optimize import linprog

def core(name):
    if name == "K4":
        E = [(i,j) for i in range(4) for j in range(i+1,4)]
    elif name == "prism":
        E = [(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(0,3),(1,4),(2,5)]
    else:
        r = int(name[1:])
        E = [(0,i+1) for i in range(r)] + [(i+1,(i+1)%r+1) for i in range(r)]
    E = sorted(tuple(sorted(e)) for e in E)
    n = 1+max(max(e) for e in E)
    m = len(E)
    aut = []
    for q in permutations(range(n)):
        f = [tuple(sorted((q[u],q[v]))) for u,v in E]
        if all(e in E for e in f):
            aut.append(tuple(E.index(e) for e in f))
    cycles = []
    for mask in range(1,1<<m):
        I = [i for i in range(m) if mask>>i & 1]
        adj = [[] for _ in range(n)]
        for i in I:
            u,v = E[i]; adj[u].append(v); adj[v].append(u)
        if any(len(a) not in (0,2) for a in adj): continue
        seen = {E[I[0]][0]}; stack = list(seen)
        while stack:
            for v in adj[stack.pop()]:
                if v not in seen: seen.add(v); stack.append(v)
        if len(seen)==len(I): cycles.append((mask,tuple(I)))
    reps = {}
    seen = set()
    for p in range(1<<m):
        if p in seen: continue
        orb = {sum(((p>>i)&1)<<a[i] for i in range(m)) for a in aut}
        reps[p] = len(orb); seen.update(orb)
    assert sum(reps.values())==1<<m
    return n,E,cycles,reps

def primitive(v):
    g = reduce(gcd,v,0)
    return tuple(x//g for x in v)

def cone(m, rows):
    # Homogeneous variables (length increments d_e, h=k-2, homogenizer z).
    D = m+2
    R = [(tuple(int(i==j) for i in range(D)), ((1<<D)-1) ^ (1<<j)) for j in range(D)]
    for j,row in enumerate(rows,D):
        val = [sum(a*b for a,b in zip(row,v)) for v,_ in R]
        pos = [i for i,x in enumerate(val) if x>0]
        neg = [i for i,x in enumerate(val) if x<0]
        nxt = [(v,act | ((1<<j) if val[i]==0 else 0)) for i,(v,act) in enumerate(R) if val[i]>=0]
        if neg and pos:
            on = [0]*j
            for i,(_,a) in enumerate(R):
                while a:
                    b=a&-a; on[b.bit_length()-1] |= 1<<i; a ^= b
            full=(1<<len(R))-1
            for i in pos:
                u,au=R[i]
                for t in neg:
                    v,av=R[t]; common=au&av
                    if common.bit_count()<D-2: continue
                    others = full ^ (1<<i) ^ (1<<t)
                    a=common
                    while a and others:
                        b=a&-a; others &= on[b.bit_length()-1]; a ^= b
                    if others: continue
                    w=primitive(tuple(val[i]*y-val[t]*x for x,y in zip(u,v)))
                    nxt.append((w,common | (1<<j)))
        R=nxt
    return [v for v,_ in R]

def rays(E,cycles,p):
    m=len(E); base=tuple(2-((p>>i)&1) for i in range(m))
    odd=[I for mask,I in cycles if (mask&p).bit_count()%2]
    rows=[tuple(int(i in I) for i in range(m))+(-2,sum(base[i] for i in I)-7) for I in odd]
    rows.sort(key=lambda r:(sum(r[:-2]),r))
    return base,odd,cone(m,rows)

@lru_cache(None)
def matrices(E,p):
    n=1+max(max(e) for e in E)
    sets=np.arange(1<<n)
    V=(sets[None,:]>>np.arange(n)[:,None])&1
    A=np.vstack([np.ones(1<<n,dtype=int),V])
    B=np.array([V[u]^V[v]^((p>>i)&1) for i,(u,v) in enumerate(E)])
    return A,B

def exact_feasible(E,p,L,K,T):
    A,B=matrices(tuple(E),p)
    a=np.array([T]+[K]*(len(A)-1),dtype=int); b=np.array(L,dtype=int)
    sol=linprog(np.zeros(A.shape[1]),A_ub=B,b_ub=b,A_eq=A,b_eq=a,
                bounds=(0,None),method="highs-ds")
    if not sol.success:
        if sol.status!=2: raise ArithmeticError(sol.message)
        return False  # Only a flag; any claimed violation needs an exact dual.
    ids=np.flatnonzero(sol.x>1e-9)
    f=[F(float(sol.x[i])).limit_denominator(10**6) for i in ids]
    den=lcm(*(x.denominator for x in f))
    w=np.array([int(x*den) for x in f],dtype=object)
    assert all(w>=0) and all(A[:,ids]@w==a.astype(object)*den) and all(B[:,ids]@w<=b.astype(object)*den)
    return True

def test_pattern(name,p):
    n,E,cycles,reps=core_cached(name)
    base,odd,R=rays(E,cycles,p)
    A,B=matrices(tuple(E),p)
    stats=[0,0,0,0]  # recession, finite, empty-plus-symmetric, explicit LP
    bad=[]
    for v in R:
        *d,h,z=v
        if z: continue
        stats[0]+=1
        # Complementary branch subsets of mass h each certify these rays.
        assert np.any(np.all(2*h*B<=np.array(d)[:,None],axis=0))
    for v in R:
        *d,h,z=v
        if not z: continue
        stats[1]+=1
        L=tuple(x+z*y for x,y in zip(d,base)); K=h+2*z; T=2*K+z
        U=[x-z*((p>>i)&1) for i,x in enumerate(L)]
        if min(U)>=0 and all(sum(U[i] for i in I)>=2*K for I in odd):
            # (U,K,0) belongs to the already certified recession cone.
            # Add mass z on the empty subset to reach total T.
            stats[2]+=1
        else:
            stats[3]+=1
            if not exact_feasible(E,p,L,K,T):
                bad.append((p,L,K,z))
    return stats,bad

core_cached=lru_cache(None)(core)
'''
with open(os.path.join(root,"subproj.py"),"x") as f:
    f.write(source)
import sys
sys.path.insert(0,root)
from subproj import core_cached,test_pattern
print("MODULE",root,flush=True)
for name in ("K4","prism","W4","W5"):
    n,E,C,P=core_cached(name)
    need=[p for p in P if any((p&mask).bit_count() in (5,7) for mask,I in C)]
    print(name,"edges",E,"cycles",len(C),"parity orbits",len(P),"orbits with a five-odd-edge cycle",len(need),flush=True)
for name in ("K4","W4"):
    t=time.monotonic(); total=[0]*4; bad=[]
    for p in core_cached(name)[3]:
        s,b=test_pattern(name,p); total=[x+y for x,y in zip(total,s)]; bad.extend(b)
    print(name,"ray counts [recession,finite,symmetric shortcut,explicit LP]",total,
          "flagged relaxation vertices",len(bad),"examples",bad[:3],"seconds",round(time.monotonic()-t,2),flush=True)
```
