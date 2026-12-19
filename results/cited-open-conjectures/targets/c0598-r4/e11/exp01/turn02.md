```python
import itertools as I
import time
from functools import lru_cache
from collections import Counter
import numpy as np
from pysat.solvers import Minicard

A = {9,18,36,21,42}
cycle = tuple((1<<((i-1)%6)) | (1<<((i+1)%6)) for i in range(6))
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def append(g,m):
    return tuple(s | (((m>>i)&1)<<len(g)) for i,s in enumerate(g))+(m,)
def paths(g,limit):
    found = []
    def visit(p,a):
        u = p[-1]
        for j in bits(g[u]&a):
            if len(p)==5:
                if p[0]<j:
                    found.append(p+(j,))
            else:
                visit(p+(j,),a & ~g[u] & ~(1<<j))
            if len(found)>=limit:
                return
    for i in range(len(g)):
        visit((i,),((1<<len(g))-1)^(1<<i))
        if len(found)>=limit:
            break
    return found
domain = [m for m in range(64) if not paths(append(cycle,m),1)]
@lru_cache(None)
def pair(m,q,e):
    return not paths(append(append(cycle,m),q|(e<<6)),1)

def Wcalc(g,depth=None):
    n=len(g)
    N=[s|(1<<i) for i,s in enumerate(g)]
    nb=[list(bits(s)) for s in N]
    a=np.array(N,dtype=np.uint32)
    W=np.uint32((1<<n)-1) ^ (a[:,None,None]|a[None,:,None]|a[None,None,:])
    Slist=[W]
    tabs=[]
    for base in range(0,n,8):
        tab=np.zeros(256,dtype=np.uint32)
        for k in range(1,256):
            j=base+(k&-k).bit_length()-1
            tab[k]=tab[k&(k-1)] | (a[j] if j<n else np.uint32(0))
        tabs.append(tab)
    while depth is None or len(Slist)<=depth:
        R=np.zeros_like(W)
        for b,t in enumerate(tabs):
            R |= t[(W>>(8*b))&255]
        for _ in range(3):
            R=np.stack([np.bitwise_and.reduce(R[:,:,vs],axis=2) for vs in nb])
        V=W&R
        Slist.append(V)
        if np.array_equal(W,V):
            break
        W=V
    return Slist

# Exact SAT/CEGAR inside this subfamily: N(2)={1,3}; all remaining
# vertices form H; vertex 11 has cycle mask 42, and vertex 12 is a
# common zero-mask witness. The other gateway types are NOT prescribed.
def search(n,sx,sy,seconds):
    end=time.monotonic()+seconds
    S=Minicard()
    nv=0
    def var():
        nonlocal nv
        nv+=1
        return nv
    def cl(*a):
        S.add_clause(list(a))
    edge={(i,j):var() for i,j in I.combinations(range(n),2)}
    def E(i,j): return edge[min(i,j),max(i,j)]
    def conj(ls):
        z=var()
        for l in ls: cl(-z,l)
        cl(z,*[-l for l in ls])
        return z
    for i,j in I.combinations(range(6),2):
        cl(E(i,j) if cycle[i]&(1<<j) else -E(i,j))
    xblock=list(range(6,6+sx-1))
    yblock=list(range(6+sx-1,11))
    other=list(range(13,n))
    ds={}
    for i in range(6,n):
        if i in xblock: ok=lambda m: m&14==2
        elif i in yblock: ok=lambda m: m&14==8
        elif i==11: ok=lambda m:m==42
        elif i==12: ok=lambda m:m==0
        else: ok=lambda m:m&14 in (0,10)
        ds[i]={m:conj([E(i,j) if m&(1<<j) else -E(i,j) for j in range(6)])
               for m in domain if ok(m)}
        cl(*ds[i].values())
    cl(E(11,12))
    for block in (xblock,yblock,other):
        for i,j in zip(block,block[1:]):
            for m,p in ds[i].items():
                for q,v in ds[j].items():
                    if m>q: cl(-p,-v)
    for i,j in I.combinations(range(6,n),2):
        e=E(i,j)
        for m,p in ds[i].items():
            for q,v in ds[j].items():
                a,b=sorted((m,q))
                f,t=pair(a,b,0),pair(a,b,1)
                if not(f or t): cl(-p,-v)
                elif not f: cl(-p,-v,e)
                elif not t: cl(-p,-v,-e)
    active={}
    for m in domain:
        if m in (0,42): continue
        ws=[conj((p[m],E(i,12))) for i,p in ds.items() if m in p and i!=12]
        if ws:
            b=var()
            cl(-b,*ws)
            active[m]=b
    S.add_atmost([-b for b in active.values()],len(active)-2)
    cl(*[b for m,b in active.items() if m not in A])
    for i in range(n):
        S.add_atmost([E(i,j) for j in range(n) if i!=j],n-13)
    for i in range(6,n):
        cl(-E(i,2))
    H=[i for i in range(n) if i not in (1,2,3)]
    def component(g):
        seen=32
        while True:
            add=seen
            for i in bits(seen): add|=g[i]
            add &= ~14
            if add==seen: return seen
            seen=add
    def pcut(p):
        cl(*[(-1 if j==i+1 else 1)*E(p[i],p[j]) for i,j in I.combinations(range(6),2)])

    state={}
    def wvar(c,r,d):
        k=c,r,d
        if k not in state:
            z=state[k]=var()
            if r in c: cl(-z)
            else:
                for p in set(c): cl(-z,-E(p,r))
        return state[k]
    cuts=set()
    stats=Counter()
    root=(1,2,3)
    target=1
    best=None
    def refine(g,ws,c,r,d):
        if r in c or any(g[u]&(1<<r) for u in c): return
        assert d>=1
        closed=[a|(1<<i) for i,a in enumerate(g)]
        nxt=ws[min(d-1,len(ws)-1)]
        opt=None
        for mv in I.product(*(bits(closed[u]) for u in c)):
            D=tuple(sorted(mv))
            if closed[r]&int(nxt[D]): continue
            safe=closed[r]&~(closed[D[0]]|closed[D[1]]|closed[D[2]])
            value=(safe.bit_count(),sum(a!=b for a,b in zip(c,mv)),mv)
            if opt is None or value<opt[0]:
                opt=(value,mv,D,safe)
        assert opt is not None
        _,mv,D,safe=opt
        key=c,r,d,mv
        if key not in cuts:
            cuts.add(key)
            replies=[]
            for j in range(n):
                if j in D: continue
                z=wvar(D,j,d-1)
                replies.append(z if j==r else conj((E(r,j),z)))
            cl(-wvar(c,r,d),*[-E(a,b) for a,b in zip(c,mv) if a!=b],*replies)
        if d>1:
            for j in bits(safe):
                refine(g,ws,D,j,d-1)
    cl(wvar(root,5,1))
    try:
        while time.monotonic()<end:
            S.conf_budget(1800)
            sat=S.solve_limited()
            if sat is None: continue
            if not sat:
                return ("UNSAT-W"+str(target),dict(stats),best)
            model=set(x for x in S.get_model() if x>0)
            g=[0]*n
            for (i,j),e in edge.items():
                if e in model:
                    g[i]|=1<<j
                    g[j]|=1<<i
            h=component(g)
            conn=h.bit_count()==len(H)
            if not conn:
                cl(*[E(i,j) for i in bits(h) for j in H if not h&(1<<j)])
                stats["component_cuts"]+=1
            bad=paths(g,24)
            for p in bad: pcut(p)
            stats["path_cuts"]+=len(bad)
            ws=Wcalc(g,target)
            survives=bool(int(ws[-1][root])&32)
            if conn and not bad:
                stats["legal_models"]+=1
                reached=max((i for i,w in enumerate(ws) if int(w[root])&32),default=-1)
                if best is None or reached>best[0]:
                    full=Wcalc(g)
                    history=[int(w[root]) for w in full]
                    st=sum(bool(full[-1][c]) for c in I.combinations_with_replacement(range(n),3))
                    best=(next((i-1 for i,w in enumerate(history) if not(w&32)),999),
                          [s&((1<<i)-1) for i,s in enumerate(g)],history,st)
                if survives:
                    if target==3 or best[0]>=3:
                        return ("FOUND-W3",dict(stats),best)
                    target+=1
                    cl(wvar(root,5,target))
                    continue
            if not survives:
                refine(g,ws,root,5,target)
                stats["game_models_cut"]+=1
        return ("UNKNOWN-W"+str(target),dict(stats),best)
    finally:
        S.delete()

best=None
for n in range(19,33):
    for sx,sy in ((5,2),(4,3)):
        result,stats,example=search(n,sx,sy,7.8)
        print(n,(sx,sy),result,stats,"last survival:",None if example is None else example[0],flush=True)
        if example is not None and (best is None or (example[0],-n)>(best[0],-best[1])):
            best=(example[0],n,(sx,sy),*example[1:])
            print("RECORD depth,n,split,earlier masks,W root history,stable multiset rows:",best,flush=True)
```
