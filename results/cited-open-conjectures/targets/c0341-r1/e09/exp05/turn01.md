```python
import os, tempfile, time
from pathlib import Path
work = Path(tempfile.mkdtemp(prefix="ico49_"))
print("WORK", work, flush=True)
src = r'''
import itertools as it, math, time
from pathlib import Path
from fractions import Fraction as Q
import networkx as nx
import numpy as np
from scipy.optimize import linprog

root = Path(__file__).parent
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
F = [v for v in it.combinations(range(12),3) if all(G.has_edge(*e) for e in it.combinations(v,2))]
FE = [tuple(E.index(e) for e in it.combinations(f,2)) for f in F]
autos = list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
def induced(items,g):
    return tuple(items.index(tuple(sorted(g[v] for v in item))) for item in items)
EP = [induced(E,g) for g in autos]
FP = [induced(F,g) for g in autos]
def freps(n):
    todo = set(it.combinations(range(20),n))
    if n==2:
        todo={s for s in todo if len(set(F[s[0]]) & set(F[s[1]]))==2}
    reps=[]
    while todo:
        s=min(todo)
        orb={tuple(sorted(p[i] for i in s)) for p in FP}
        reps.append((s,len(orb)))
        todo-=orb
    return reps
def stabilizer(s):
    return [p for p,f in zip(EP,FP) if tuple(sorted(f[i] for i in s))==s and p!=tuple(range(30))]
def canon(A,perms):
    def key(B):
        return np.ascontiguousarray(B).view('S30').ravel()
    for p in perms:
        if not len(A): break
        A=A[key(A)<=key(A[:,p])]
    return A

# Join face triples on their already-assigned edges. Only an exhausted
# recursion yields rows; there is no LP or tolerance in this enumeration.
def length_batches(s):
    sums=[4 if i in s else 9 for i in range(20)]
    seen=set(); todo=set(range(20)); steps=[]
    while todo:
        def score(i):
            old=sum(e in seen for e in FE[i])
            free=3-old
            return (0 if not free else math.comb(sums[i]-old-1,free-1),-old,sums[i],i)
        i=min(todo,key=score); todo.remove(i)
        old=[e for e in FE[i] if e in seen]
        new=[e for e in FE[i] if e not in seen]
        seen.update(new)
        groups=[[] for _ in range(8**len(old))]
        for a in range(1,sums[i]-1):
            for b in range(1,sums[i]-a):
                q=(a,b,sums[i]-a-b)
                code=sum(q[j]*8**j for j in range(len(old)))
                groups[code].append(q[len(old):])
        counts=np.array(list(map(len,groups)),dtype=np.int32)
        starts=np.cumsum(counts)-counts
        vals=np.array([v for g in groups for v in g],dtype=np.uint8).reshape((int(counts.sum()),len(new)))
        steps.append((old,new,counts,starts,vals))
    def rec(A,d):
        if d==len(steps):
            yield A
            return
        old,new,counts,starts,vals=steps[d]
        code=np.zeros(len(A),np.int32)
        for j,e in enumerate(old): code+=A[:,e].astype(np.int32)*8**j
        n=counts[code]
        if not n.any(): return
        if n.max()==1:
            ok=n!=0
            B=A[ok]
            if new: B[:,new]=vals[starts[code[ok]]]
        else:
            ix=np.repeat(np.arange(len(A)),n)
            B=A[ix]
            local=np.arange(len(ix))-np.repeat(np.cumsum(n)-n,n)
            B[:,new]=vals[starts[code[ix]]+local]
        for lo in range(0,len(B),12000):
            yield from rec(B[lo:lo+12000],d+1)
    yield from rec(np.zeros((1,30),dtype=np.uint8),0)

# Eliminate core vertices in the parity double cover. For each active
# pair retain the shortest same-sheet and opposite-sheet route.
# A pair of routes of opposite parity certifies an odd closed walk.
# Conversely, compress a shortest simple odd cycle until two vertices remain.
def odd_girth(A):
    A=A.T
    inf=np.uint8(48)
    D={}
    for (u,v),x in zip(E,A):
        odd=(x&1)!=0
        D[u,v]=(np.where(odd,inf,x),np.where(odd,x,inf))
    best=np.full(A.shape[1],inf,np.uint8)
    key=lambda a,b: (min(a,b),max(a,b))
    for u in range(12):
        nb=[v for v in range(u+1,12) if (u,v) in D]
        for a,b in it.combinations(nb,2):
            ae,ao=D[u,a]; be,bo=D[u,b]
            ev=np.minimum(ae+be,ao+bo)
            od=np.minimum(ae+bo,ao+be)
            if (a,b) in D:
                e,o=D[a,b]
                ev=np.minimum(ev,e); od=np.minimum(od,o)
            ev=np.minimum(ev,inf); od=np.minimum(od,inf)
            D[a,b]=(ev,od)
            np.minimum(best,ev+od,out=best)
    return best

M=((np.arange(4096)[:,None]>>np.arange(12))&1).astype(np.int16)
T=np.stack([M[:,u]*M[:,v] for u,v in E],axis=1)
def center_lp(L):
    L=np.asarray(L,dtype=int)
    keep=~T[:,L==1].any(axis=1)
    eq=np.vstack((np.ones(int(keep.sum()),int),M[keep].T))
    rhs=np.array([7]+[3]*12)
    sg=np.where(L%2,1,-1)
    ub=T[keep].T*sg[:,None]
    bd=np.where(L%2,L//2,L//2-3)
    r=linprog(np.zeros(eq.shape[1]),A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=bd,method="highs")
    if not r.success: return ("unverified LP status",r.status)
    ix=np.flatnonzero(r.x>1e-10)
    wt=[Q(float(x)).limit_denominator(10**7) for x in r.x[ix]]
    den=math.lcm(*(w.denominator for w in wt))
    z=np.array([int(w*den) for w in wt],dtype=object)
    assert min(z)>0 and np.all(eq[:,ix]@z==rhs.astype(object)*den)
    assert np.all(ub[:,ix]@z<=bd.astype(object)*den)
    return (den,list(zip(np.flatnonzero(keep)[ix].tolist(),z.tolist())))

def seed_reps(n):
    pole=0
    opp=next(v for v,d in nx.single_source_shortest_path_length(G,pole).items() if d==3)
    rings=[set(G[pole]),set(G[opp])]
    long=[i for i,e in enumerate(E) if any(set(e)<=r for r in rings)]
    seeds={}
    for short in it.combinations(long,n):
        L=np.ones(30,np.uint8); L[long]=7; L[list(short)]=2
        k=min(L[list(p)].tobytes() for p in EP)
        seeds[k]=seeds.get(k,0)+1
    return seeds

def enumerate_rep(s,orbit):
    file=root/("four_"+"_".join(map(str,s))+".bin")
    if file.exists(): return None
    tmp=file.with_suffix(".part")
    raw=classes=eligible=0
    perms=stabilizer(s)
    with tmp.open("wb") as out:
        for A in length_batches(s):
            raw+=len(A)
            A=canon(A,perms)
            classes+=len(A)
            if not len(A): continue
            d=odd_girth(A)
            assert np.all(d<=9)
            ok=d==9
            eligible+=int(ok.sum()); out.write(A[ok].tobytes())
    tmp.replace(file)
    (file.with_suffix(".counts")).write_text(f"{raw} {classes} {eligible} {orbit}\n")
    return raw,classes,eligible
'''
(work/"search.py").write_text(src)
import sys
sys.path.insert(0,str(work))
import search as h
import numpy as np
print("edges",h.E)
reps=h.freps(4)
print("four-square face orbits",len(reps),"orbit sizes sum",sum(n for _,n in reps))
print("adjacent two-square orbits",h.freps(2))
for n in [2]:
    for k,mult in h.seed_reps(n).items():
        L=np.frombuffer(k,np.uint8)
        d=int(h.odd_girth(L[None,:])[0])
        print("four-square seed",list(map(int,np.flatnonzero(L==2))),
              "long",list(map(int,np.flatnonzero(L==7))),"multiplicity",mult,
              "odd girth",d,"exact mass (scale, mask/multiplicity)" if d==9 else "",
              h.center_lp(L) if d==9 else "",flush=True)
start=time.monotonic()
for i,(s,n) in enumerate(reps):
    result=h.enumerate_rep(s,n)
    print("orbit",i,s,"size",n,"counts(raw,canonical,odd-girth-9)",result,flush=True)
    if time.monotonic()-start>175: break
```
