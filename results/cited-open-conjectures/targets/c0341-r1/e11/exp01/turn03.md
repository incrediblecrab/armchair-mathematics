```python
from itertools import combinations, permutations
from collections import Counter
from math import gcd
from functools import reduce
from time import monotonic
import ctypes.util

E=[(u,v) for u,v in combinations(range(6),2) if u//2!=v//2]
J={e:i for i,e in enumerate(E)}
cuts=[tuple(((s>>u)^(s>>v))&1 for u,v in E) for s in range(32)]
Crows=[]; bad=[]
for n in range(3,7):
    for C in permutations(range(6),n):
        if min(C)!=C[0] or C[1]>C[-1]: continue
        es=[tuple(sorted(e)) for e in zip(C,C[1:]+C[:1])]
        if not all(e in J for e in es): continue
        for f in range(1,n+1,2):
            for F in combinations(es,f):
                r=tuple(-1 if e in F else 1 if e in es else 0 for e in E)+(f-1,)
                if sum(set(e)<=set(C) for e in E)==n: Crows.append(r)
                if f==5: bad.append(r)
autos=[tuple(J[tuple(sorted((p[u],p[v])))] for u,v in E)
       for p in permutations(range(6))
       if all(tuple(sorted((p[u],p[v]))) in J for u,v in E)]
def images(r): return {tuple(r[i] for i in a)+r[12:] for a in autos}
reps=[r for r in bad if r==min(images(r))]
def dot(r,v): return sum(a*b for a,b in zip(r,v))
def norm(x): 
    d=reduce(gcd,x)
    return tuple(i//d for i in x)
print("isl",ctypes.util.find_library("isl"),"orbit sizes",[len(images(r)) for r in reps],flush=True)

# For even integer p, the only way the unit empty layer can fail is K=0
# on a signed cycle with five negatives: K is nonnegative and even.
# Enumerate the entire bounded q-relaxation on each such face, including
# nonlattice vertices. Homogeneous coordinates are (p_1,...,p_12,g,t),
# representing (x,q)=(p/g,t/g).
def face_vertices(r):
    cs=[v for v in cuts if dot(r,v+(1,))==0]
    facets={tuple(i for i,v in enumerate(cs) if dot(h,v+(1,))==0) for h in Crows}
    facets=[set(f) for f in facets if 0<len(f)<len(cs)]
    facets=[f for f in facets if not any(f<h for h in facets)]
    V=[tuple((7 if t else 1)*x for x in c)+((7 if t else 1),t)
       for t in (0,1) for c in cs]
    M=[(1<<(len(facets)+t))|sum(1<<j for j,f in enumerate(facets) if i in f)
       for t in (0,1) for i in range(len(cs))]
    bit=len(facets)+2
    trace=[]
    for i in range(12):
        for lower in (True,False):
            sl=[v[i]-2*v[13] if lower else v[12]-v[i]-v[13] for v in V]
            neg=[j for j,s in enumerate(sl) if s<0]
            pos=[j for j,s in enumerate(sl) if s>0]
            if not neg: continue
            assert pos
            vn=[v for v,s in zip(V,sl) if s>=0]
            mn=[m|(1<<bit) if s==0 else m for m,s in zip(M,sl) if s>=0]
            # Test adjacency by the minimal common face: it must contain
            # only the two endpoints. Incidence is stored as Python bitsets.
            inc=[sum(1<<j for j,m in enumerate(M) if m>>k&1) for k in range(bit)]
            incorder=sorted(range(bit),key=lambda k:inc[k].bit_count())
            full=(1<<len(V))-1
            for j in neg:
                relevant=[k for k in incorder if M[j]>>k&1]
                for h in pos:
                    common=M[j]&M[h]
                    occ=full
                    for k in relevant:
                        if common>>k&1:
                            occ &= inc[k]
                            if occ.bit_count()==2: break
                    if occ.bit_count()!=2: continue
                    vn.append(norm(tuple(sl[h]*x-sl[j]*y for x,y in zip(V[j],V[h]))))
                    mn.append(common|(1<<bit))
            V,M=vn,mn; bit+=1
        trace.append(len(V))
    assert len(V)==len(set(V))
    return cs,V,trace

for i,r in enumerate(reps):
    t0=monotonic()
    cs,V,trace=face_vertices(r)
    stab=[a for a in autos if tuple(r[j] for j in a)==r[:12]]
    canon=lambda v:min(tuple(v[j] for j in a)+v[12:] for a in stab)
    U={canon(v) for v in V if v[13]}
    print("orbit",i,"r",r,"cuts",len(cs),"clip sizes",trace,
          "positive-q representatives",len(U),"q histogram (t,g)",
          dict(Counter((v[13]//gcd(*v[12:]),v[12]//gcd(*v[12:])) for v in U)),
          "sec",round(monotonic()-t0,2),flush=True)
```
