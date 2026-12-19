```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from math import factorial
import hashlib, struct, time
import networkx as nx
import numpy as np

Rs = [
    (1442,2821,3210,1812,2472,3601,3968,597,91,234,109,118),
    (682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118),
]
live_traces = [
    (0,234,597,725,746,3968,4032),
    (0,85,106,420,1554,2696,3329),
]
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def edge(g,i,j):
    g[i]|=1<<j
    g[j]|=1<<i

def make(r,tr,edges=(),extra=0):
    g=list(r)+[0]*(1+len(tr)+extra)
    for j,s in enumerate(tr,13):
        for i in bits(s|(1<<12)):
            edge(g,i,j)
    for i,j in edges:
        edge(g,13+i,13+j)
    return g

def path6(g):
    def dfs(p,blocked):
        if len(p)==6:return p
        i=p[-1]
        for j in bits(g[i]&~blocked):
            w=dfs(p+(j,),blocked|g[i]|1<<i)
            if w:return w
    for i in range(len(g)):
        w=dfs((i,),1<<i)
        if w:return w

def trap(g,h,k,full=False):
    n=len(g);zone=(1<<h)-1
    N=[s|(1<<i) for i,s in enumerate(g)]
    T=np.full((n,)*k,zone,dtype=np.uint32)
    for j in range(k):
        dims=[1]*k;dims[j]=n
        T &= ~np.asarray(N,dtype=np.uint32).reshape(dims)
    tab=[]
    for o in range(0,h,8):
        A=[0]*256
        for z in range(1,256):
            i=(z&-z).bit_length()-1+o
            A[z]=A[z&(z-1)]|(N[i]&zone if i<h else 0)
        tab.append(np.asarray(A,dtype=np.uint32))
    moves=[list(bits(z)) for z in N]
    depth=0
    while True:
        if not full and not np.all(T):
            return False,depth,tuple(map(int,np.argwhere(T==0)[0]))
        U=np.zeros_like(T)
        for j,t in enumerate(tab):
            U|=t[(T>>(8*j))&255]
        for ax in range(k):
            a=np.moveaxis(U,ax,0)
            b=np.empty_like(a)
            for i,z in enumerate(moves):
                b[i]=np.bitwise_and.reduce(a[z],axis=0)
            U=np.moveaxis(b,0,ax)
        U&=T
        if np.array_equal(U,T):
            return bool(np.all(T)),depth,T if full else None
        T=U;depth+=1

# For fixed R and chosen traces, all unknown edges have both endpoints
# outside R. Thus forced-edge wins for a confined robber prune upwards.
# This implication is NOT used for unrestricted cop wins.
def setup(r,types,d):
    opt={}
    for s,t in combinations_with_replacement(types,2):
        good=[]
        for e in (0,1):
            g=make(r,[s,t],[(0,1)] if e else [])
            if not path6(g) and trap(g,12,2)[0]:good.append(e)
        opt[s,t]=good
    return opt

def template(tr,opt):
    forced=[];optional=[]
    for i,j in combinations(range(len(tr)),2):
        a=opt[tr[i],tr[j]]
        if not a:return None
        if a==[1]:forced.append((i,j))
        if a==[0,1]:optional.append((i,j))
    return forced,optional

def same_color_canon(tr,E):
    # The only freely permuted vertices needed for this canonical key
    # are those incident with chosen optional edges; pad the other
    # vertices of their trace class with isolated vertices implicitly.
    used=sorted({v for e in E for v in e})
    if not used:return ()
    classes={}
    for i in used:classes.setdefault(tr[i],[]).append(i)
    maps=[(vs,tuple(i for i,s in enumerate(tr) if s==t)[:len(vs)])
          for t,vs in sorted(classes.items())]
    best=None
    def rec(j,m):
        nonlocal best
        if j==len(maps):
            a=tuple(sorted(tuple(sorted((m[i],m[k]))) for i,k in E))
            if best is None or a<best:best=a
            return
        vs,z=maps[j]
        for p in permutations(z):
            m.update(zip(vs,p))
            rec(j+1,m)
    rec(0,{})
    return best

atlas5=[g for g in nx.graph_atlas_g() if len(g)==5]
def assignments(r,tr,forced,optional,ex,d):
    colors=tr+((-1,) if ex else ())
    base=make(r,tr,forced,ex)
    rem=[d-base[13+i].bit_count() for i in range(len(colors))]
    if ex:
        optional=optional+[(i,len(tr)) for i in range(len(tr))]
    optional=[(i,j) for i,j in optional if rem[i]>0 and rem[j]>0]
    active=sorted({i for e in optional for i in e})
    # Atlas shortcut for the full ten-edge freedom on five equal traces.
    if (len(active)==5 and len(optional)==10
        and len({colors[i] for i in active})==1 and min(rem[i] for i in active)>=4):
        for H in atlas5:
            E=[(active[min(i,j)],active[max(i,j)]) for i,j in H.edges()]
            aut=sum(1 for _ in nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
            yield E,120//aut
        return
    hist=Counter()
    def dfs(i,E):
        if i==len(optional):
            if ex and not any(len(tr) in e for e in E):return
            hist[same_color_canon(colors,E)]+=1
            return
        a,b=optional[i]
        dfs(i+1,E)
        if min(rem[a],rem[b])>0:
            rem[a]-=1;rem[b]-=1;E.append((a,b))
            dfs(i+1,E)
            E.pop();rem[a]+=1;rem[b]+=1
    dfs(0,[])
    yield from hist.items()

started=time.monotonic()
for rid,(r,types) in enumerate(zip(Rs,live_traces)):
    opt=setup(r,types,10)
    # Test every subset of DISTINCT traces with its forced edges only,
    # saving inclusion-minimal winning sets plus an initial placement and
    # its exact elimination round. A zero trace is a real vertex here.
    prune={}
    for k in range(1,len(types)+1):
        for sub in combinations(types,k):
            if any(set(z)<=set(sub) for z in prune):continue
            tmp=template(sub,opt)
            if tmp is None:continue
            g=make(r,sub,tmp[0])
            ok,depth,pos=trap(g,12,2)
            if not ok:prune[sub]=(depth,pos)
    print("R",rid,"minimal forced-edge winning subsets "
          "(traces: [round, placement in R,v,sub order]):",prune,flush=True)
    for n in (22,23):
        C=Counter()
        dig=hashlib.sha256()
        for d in range(1,n-12):
            ex=n-13-d
            for tr in combinations_with_replacement(types,d):
                if not tr[-1]:continue
                if max(r[i].bit_count()+sum(s>>i&1 for s in tr) for i in range(12))>d:continue
                if any(1+s.bit_count()>d for s in tr):continue
                tmp=template(tr,opt)
                if tmp is None:continue
                forced,optional=tmp
                lo=make(r,tr,forced)
                if max(x.bit_count() for x in lo)>d:continue
                C["forced_degree_multisets"]+=1
                if any(set(z)<=set(tr) for z in prune):
                    C["subset_win"]+=1;continue
                ev,depth,pos=trap(lo,12,2)
                if not ev:
                    C["full_forced_win"]+=1
                    print("forced-edge pruning certificate",rid,n,d,tr,depth,pos,flush=True)
                    continue
                assert ex in (0,1),(rid,n,d,tr,ex)
                C["enumerated_multisets"]+=1
                for E,multiplicity in assignments(r,tr,forced,optional,ex,d):
                    g=make(r,tr,forced+list(E),ex)
                    assert max(a.bit_count() for a in g)==g[12].bit_count()==d
                    assert not ex or g[-1]
                    C["degree_feasible_labeled"]+=multiplicity
                    C["degree_feasible_orbits"]+=1
                    if path6(g):continue
                    C["P6_free_labeled"]+=multiplicity
                    ev,_,_=trap(g,12,2)
                    if not ev:continue
                    C["parked_fail_labeled"]+=multiplicity
                    C["parked_fail_orbits"]+=1
                    free,dep,pos=trap(g,n,3)
                    dig.update(struct.pack("<"+"I"*n,*g))
                    if free:
                        C["unrestricted_fail_orbits"]+=1
                        _,_,T=trap(g,n,3,full=True)
                        print("COUNTEREXAMPLE:",g,"closed relation by placement:",
                              [int(T[p]) for p in combinations_with_replacement(range(n),3)],
                              flush=True)
                    else:
                        C[f"unrestricted_win_round_{dep}_orbits"]+=1
        print("R,host order,counts,parked-failure adjacency digest:",
              rid,n,dict(C),dig.hexdigest(),flush=True)
print("elapsed seconds",round(time.monotonic()-started,2))
```
