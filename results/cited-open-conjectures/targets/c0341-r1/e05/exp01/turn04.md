```python
import itertools as it
import time
from collections import Counter
from fractions import Fraction
from functools import lru_cache

import numpy as np
from pysat.solvers import Minisat22
from scipy.optimize import linprog

start = time.monotonic()
E = [e for e in it.combinations(range(6), 2) if e[0] % 3 != e[1] % 3]
P = [e for e in E if e[1] >= 3]
F = (0, 1, 2)
faces = [(0, 1, 5), (0, 4, 5), (3, 4, 5)]
allowed = {1:(0,), 2:(2,3), 3:(0,1), 4:(1,2,3), 5:(0,1,2), 8:(0,1,2,3)}
seeds = [
    (1,1,1,1,4,1,4,2,2), (1,1,1,1,2,3,4,2,2), (1,1,1,2,2,2,4,3,2),
    (1,1,1,1,1,1,2,2,2), (1,1,2,1,1,2,1,1,2),
    (1,1,1,1,3,1,2,2,2), (1,1,2,1,4,2,3,1,2),
    (1,1,2,1,2,4,3,1,2), (1,1,2,1,3,3,3,1,2),
    (1,1,2,2,4,1,2,2,2), (1,1,2,4,1,2,1,1,2)
]
perms = list(it.permutations(range(3)))
def move(L, p):
    def f(i):
        return p[i % 3] + 3*(i//3)
    d = {tuple(sorted((f(i),f(j)))):l for (i,j),l in zip(P,L)}
    return tuple(d[e] for e in P)

def cover(n, edges):
    d = np.full((2*n,2*n), 1000, dtype=np.int32)
    np.fill_diagonal(d, 0)
    for i,j,l in edges:
        for b in range(2):
            x,y = 2*i+b, 2*j+(b^(l&1))
            d[x,y] = d[y,x] = min(d[x,y],l)
    for v in range(2*n):
        d = np.minimum(d,d[:,v,None]+d[v,None,:])
    return d

def og(d):
    return int(np.diag(d[::2,1::2]).min())

colors = [i for i in range(128) if i.bit_count()==3]
pc = np.array([i.bit_count() for i in range(128)],dtype=np.uint8)
def key(x,y,z):
    return ((pc[x&y].astype(np.int32)*4+pc[x&z])*4+pc[y&z])*4+pc[x&y&z]
rep = {}
for b,c in it.product(colors,repeat=2):
    rep.setdefault(int(key(7,b,c)),(7,b,c))
corners = [rep[k] for k in sorted(rep)]
orb = np.full(256,255,dtype=np.uint8)
for r,A in enumerate(corners):
    orb[key(*A)] = r
assert len(corners)==35

# Exact cap masks and all two-face center relations, normalized by color permutations.
Q = list(np.array(list(it.product(colors,repeat=3)),dtype=np.uint8).T)
S = np.zeros(4**9,dtype=np.uint64)
groups = {}
for r,A in enumerate(corners):
    V = list(A)+Q
    t = {e:pc[V[e[0]]&V[e[1]]] for e in E}
    u = np.zeros(len(Q[0]),dtype=np.int32)
    for e in P:
        u = 4*u+t[e]
    S[u] |= np.uint64(1<<r)
    u = np.zeros(len(Q[0]),dtype=np.int32)
    for i,e in enumerate(E):
        u |= t[e].astype(np.int32) << (2*i)
    for h,f in enumerate(faces):
        s = orb[key(*(V[i] for i in f))]
        for j in np.unique(s):
            groups[h,r,int(j)] = np.unique(u[s==j]).tolist()
S = S.reshape((4,)*9)
def capkey(L):
    d = cover(6,[(i,j,l) for (i,j),l in zip(P,L)])
    assert og(d)>=9
    metric = tuple(int(min(d[2*i,2*j+b],8-b))
                   for i,j in it.combinations(range(3),2) for b in range(2))
    mask = int(np.bitwise_or.reduce(S[np.ix_(*(allowed[l] for l in L))].ravel()))
    return metric,mask

lab = sorted({move(L,p) for L in seeds for p in perms})
byL = {L:capkey(L) for L in lab}
states = sorted(set(byL.values()),key=lambda z:(z[1].bit_count(),z))
reps = [min(L for L in lab if byL[L]==z) for z in states]
trans = {(i,p):states.index(byL[move(L,p)]) for i,L in enumerate(reps) for p in perms}
orbits = [[r for r in range(35) if m>>r&1] for _,m in states]
print("Oriented cap states by number of admissible triples:",
      sorted(Counter(map(len,orbits)).items()),flush=True)
print("Center edge order",E,"private cap edge order",P,flush=True)

# Quotient ordered cap pairs by actual symmetries of the marked octahedron,
# including symmetries exchanging the two faces.
autos = [tuple(p[i%3]+3*((i//3)^sw[i%3]) for i in range(6))
         for p in perms for sw in it.product(range(2),repeat=3)]
tasks = []
for h,f in enumerate(faces):
    fs = [F,f]
    maps = []
    for g in autos:
        ims = [tuple(g[v] for v in a) for a in fs]
        if {frozenset(a) for a in ims}!={frozenset(a) for a in fs}:
            continue
        dest = [next(j for j,a in enumerate(fs) if set(a)==set(im)) for im in ims]
        ps = [tuple(fs[d].index(v) for v in im) for im,d in zip(ims,dest)]
        maps.append((dest,ps))
    for a,b in it.product(range(len(states)),repeat=2):
        images = set()
        for dest,ps in maps:
            u = [None,None]
            for i,c in enumerate((a,b)):
                u[dest[i]] = trans[c,ps[i]]
            images.add(tuple(u))
        if (a,b)==min(images):
            tasks.append((max(len(orbits[a]),len(orbits[b])),
                          len(orbits[a])+len(orbits[b]),a+b,h,a,b,len(images)))
tasks.sort()
print("Symmetry classes to test",len(tasks),"by tier and face",
      sorted(Counter((z[0],z[3]) for z in tasks).items()),flush=True)

# C selects a center length 1..5; selecting none means unrestricted length 8.
# B means that this center path forbids endpoint overlap t.
# X means that an available path has the parity of d and length at most d.
def C(e,l): return 1+5*e+l-1
def B(e,t): return 61+4*e+t
def X(e,d): return 109+6*e+d-1
base = []
for e in range(12):
    for l,m in it.combinations(range(1,6),2):
        base.append([-C(e,l),-C(e,m)])
    for t in range(4):
        bad = [C(e,l) for l in range(1,6) if t not in allowed[l]]
        base.append([-B(e,t)]+bad)
        base.extend([[-j,B(e,t)] for j in bad])
    for l in range(1,6):
        base.extend([[-C(e,l),X(e,d)] for d in range(l,7,2)])

# A short odd closed walk, after projecting cap excursions, contains a
# simple odd cycle in the terminal multigraph (possibly a parallel-edge
# 2-cycle). Bounds summing to 7 cover totals 3 and 5 by parity padding.
ei = {e:i for i,e in enumerate(E)}
for n in range(2,7):
    splits = [tuple(y-x for x,y in zip((0,)+s,s+(7,)))
              for s in it.combinations(range(1,7),n-1)]
    for cyc in it.permutations(range(6),n):
        if cyc[0]!=min(cyc) or (n>2 and cyc[1]>cyc[-1]):
            continue
        es = [ei.get(tuple(sorted(e))) for e in zip(cyc,cyc[1:]+cyc[:1])]
        if None not in es:
            base.extend([[-X(e,d) for e,d in zip(es,ds)] for ds in splits])

@lru_cache(maxsize=180000)
def block(code):
    return tuple(B(i,(code>>(2*i))&3) for i in range(12))

def private_edges(h,a,b):
    out = []
    for j,(f,c) in enumerate(((F,a),(faces[h],b))):
        v = list(f)+list(range(6+3*j,9+3*j))
        out.extend((v[i],v[k],l) for (i,k),l in zip(P,reps[c]))
    return out

def fractional(h,a,b,L):
    # Units of 1/7: each local distribution has mass 7 and marginals 3.
    bits = ((np.arange(64)[:,None]>>np.arange(6))&1).T
    eq,be,ub,bu = [],[],[],[]
    def row(j,v):
        x=np.zeros(192,dtype=np.int64)
        x[64*j:64*j+64]=v
        return x
    for j in range(3):
        for v,rhs in [(np.ones(64,dtype=int),7)]+[(s,3) for s in bits]:
            eq.append(row(j,v)); be.append(rhs)
    for j,(f,c) in enumerate(((F,a),(faces[h],b)),1):
        for z in range(8):
            pattern = (z>>np.arange(3))&1
            q0 = (bits[list(f)]==pattern[:,None]).all(axis=0)
            q1 = (bits[:3]==pattern[:,None]).all(axis=0)
            eq.append(row(0,q0)-row(j,q1)); be.append(0)
    for j,(es,ls) in enumerate(((E,L),(P,reps[a]),(P,reps[b]))):
        for (u,v),l in zip(es,ls):
            ub.append(row(j,(bits[u]^bits[v])!=(l&1))); bu.append(l)
    res=linprog(np.zeros(192),A_ub=ub,b_ub=bu,A_eq=eq,b_eq=be,method="highs-ds")
    if not res.success:
        return ("LP not certified",res.status,res.message)
    w=[Fraction(float(x)).limit_denominator(10**7) for x in res.x]
    def dot(r): return sum((w[i]*int(r[i]) for i in np.flatnonzero(r)),Fraction())
    assert min(w)>=0 and all(dot(r)==v for r,v in zip(eq,be)) and all(dot(r)<=v for r,v in zip(ub,bu))
    return ("exact rational feasible",[(i,str(x)) for i,x in enumerate(w) if x])

cnt = Counter()
labeled = Counter()
unknown = []
last = None
for ix,(tier,_,__,h,a,b,mult) in enumerate(tasks):
    if tier!=last:
        if last is not None:
            print("Finished tier",last,"cumulative classes",sorted(cnt.items()),
                  "elapsed",round(time.monotonic()-start,1),flush=True)
        last=tier
    if time.monotonic()-start>265:
        print("Time stop before task",ix,flush=True)
        break
    private = private_edges(h,a,b)
    d = cover(12,private)
    if og(d)<9:
        status="caps already short-odd"
    else:
        with Minisat22(bootstrap_with=base) as sat:
            for e,(i,j) in enumerate(E):
                for v in range(1,7):
                    if d[2*i,2*j+(v&1)]<=v:
                        sat.add_clause([X(e,v)])
                for l in range(1,6):
                    if d[2*i,2*j+1-(l&1)]+l<=7:
                        sat.add_clause([-C(e,l)])
            cs = set()
            for r,s in it.product(orbits[a],orbits[b]):
                cs.update(groups.get((h,r,s),()))
            sat.append_formula([block(c) for c in cs])
            sat.conf_budget(30000)
            ans = sat.solve_limited()
            if ans is True:
                positive=set(x for x in sat.get_model() if x>0)
                L=tuple(next((l for l in range(1,6) if C(e,l) in positive),8) for e in range(12))
                full=cover(12,private+[(i,j,l) for (i,j),l in zip(E,L)])
                assert og(full)>=9
                assert not any(all(((c>>(2*e))&3) in allowed[l] for e,l in enumerate(L)) for c in cs)
                print("NO INTEGRAL (7:3) COLORING: face",faces[h],"center",L,
                      "private caps",reps[a],reps[b],"full odd girth",og(full),flush=True)
                print("Fractional test",fractional(h,a,b,L),flush=True)
                status="integral obstruction"
            elif ans is False:
                status="all eligible centers integrally colorable"
            else:
                status="conflict budget"
                unknown.append((h,a,b))
    cnt[tier,h,status]+=1
    labeled[tier,h,status]+=mult
    if status=="integral obstruction":
        break
    if (ix+1)%200==0:
        print("Progress",ix+1,"classes; unknown",len(unknown),
              "elapsed",round(time.monotonic()-start,1),flush=True)
print("Class counts",sorted(cnt.items()))
print("Oriented cap-pair counts",sorted(labeled.items()))
print("Unknown first ten",unknown[:10],"elapsed",round(time.monotonic()-start,1))
```
