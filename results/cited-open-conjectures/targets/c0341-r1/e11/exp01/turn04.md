```python
from itertools import combinations, permutations
from functools import reduce
from math import gcd, lcm
from fractions import Fraction
from collections import Counter
import numpy as np
from scipy.optimize import linprog

E = [e for e in combinations(range(6), 2) if e[0]//2 != e[1]//2]
J = {e:i for i,e in enumerate(E)}
cuts = [tuple(((s>>u) ^ (s>>v)) & 1 for u,v in E) for s in range(32)]
rows, exceptional = [], []
for n in range(3,7):
    for C in permutations(range(6),n):
        if C[0] != min(C) or C[1] > C[-1]: continue
        es = [tuple(sorted(e)) for e in zip(C,C[1:]+C[:1])]
        if not all(e in J for e in es): continue
        chordless = sum(set(e) <= set(C) for e in E) == n
        for f in range(1,n+1,2):
            for F in combinations(es,f):
                r = tuple(-1 if e in F else int(e in es) for e in E)+(f-1,)
                if chordless: rows.append(r)
                if f == 5: exceptional.append(r)
autos = [tuple(J[tuple(sorted((p[u],p[v])))] for u,v in E)
         for p in permutations(range(6))
         if all(tuple(sorted((p[u],p[v]))) in J for u,v in E)]
def action(v,a): return tuple(v[i] for i in a)+v[12:]
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def prim(v):
    d = reduce(gcd,v)
    return tuple(x//d for x in v)
reps = [r for r in exceptional if r == min(action(r,a) for a in autos)]

def clip(V,M,bit,sl):
    neg = [i for i,s in enumerate(sl) if s<0]
    pos = [i for i,s in enumerate(sl) if s>0]
    if not neg: return V,M,bit
    newbit = 1<<bit
    U = [v for v,s in zip(V,sl) if s>=0]
    N = [m | (newbit if s==0 else 0) for m,s in zip(M,sl) if s>=0]
    inc = [sum(1<<j for j,m in enumerate(M) if m>>k&1) for k in range(bit)]
    order = sorted(range(bit),key=lambda k:inc[k].bit_count())
    full = (1<<len(V))-1
    for i in neg:
        use = [k for k in order if M[i]>>k&1]
        for j in pos:
            common = M[i]&M[j]
            occ = full
            for k in use:
                if common>>k&1:
                    occ &= inc[k]
                    if occ.bit_count()==2: break
            if occ.bit_count()!=2: continue
            U.append(prim(tuple(sl[j]*a-sl[i]*b for a,b in zip(V[i],V[j]))))
            N.append(common|newbit)
    assert len(U)==len(set(U))
    return U,N,bit+1

def zero_face(r):
    cs = [c for c in cuts if dot(r,c+(1,))==0]
    fs = {frozenset(i for i,c in enumerate(cs) if dot(h,c+(1,))==0) for h in rows}
    fs = [s for s in fs if 0<len(s)<len(cs)]
    fs = [s for s in fs if not any(s<t for t in fs)]
    V = [tuple(g*x for x in c)+(g,t) for g,t in [(1,0),(7,1)] for c in cs]
    M = [(1<<(len(fs)+t)) | sum(1<<k for k,s in enumerate(fs) if i in s)
         for t in (0,1) for i in range(len(cs))]
    bit = len(fs)+2
    for i in range(12):
        V,M,bit = clip(V,M,bit,[v[i]-2*v[13] for v in V])
        V,M,bit = clip(V,M,bit,[v[12]-v[13]-v[i] for v in V])
    return V

T = np.array([[(s>>i)&1 for s in range(64)] for i in range(6)],int)
D = np.array([T[i]^T[j] for i,j in E])
eq = np.vstack((np.ones(64,int),T))
H = np.vstack((D,-D))
def coloring(v):
    p,g,t = np.array(v[:12]),v[12],v[13]
    eqb = np.array([2*g-4*t]+[g-3*t]*6)
    ub = np.r_[2*p,4*t-2*p]
    res = linprog(np.zeros(64),A_ub=H,b_ub=ub,A_eq=eq,b_eq=eqb,method="highs")
    if not res.success: return None
    z = [Fraction(float(x)).limit_denominator(100000) for x in res.x]
    m = lcm(*(x.denominator for x in z))
    Z = np.array([int(m*x) for x in z],dtype=object)
    assert min(Z)>=0 and all(eq@Z==m*eqb) and all(H@Z<=m*ub)
    return (m,sum(x>0 for x in Z))

union = set()
for i,r in enumerate(reps):
    V = zero_face(r)
    stab = [a for a in autos if action(r,a)==r]
    U = sorted({min(action(v,a) for a in stab) for v in V if v[13]})
    for v in U: union.add(min(action(v,a) for a in autos))
    stats = Counter()
    for v in U:
        cert = coloring(v)
        if cert is None: print("FAILED",r,v,flush=True)
        stats[cert] += 1
    print("orbit",i,"q=0 cuts",sum(v[13]==0 for v in V),
          "positive vertices",len(V)-sum(v[13]==0 for v in V),
          "tested up to stabilizer",len(U),"certificate (multiplier,support):",dict(stats),
          "primitive t histogram",dict(Counter(v[13] for v in U)),flush=True)
print("distinct positive vertices up to full core symmetry across all zero faces",len(union))
```
