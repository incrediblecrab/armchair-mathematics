```python
import itertools as I, collections as C, functools, time, hashlib
import numpy as np
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool

start = time.monotonic()
F = 16383
def bits(m):
    return [j for j in range(m.bit_length()) if m >> j & 1]

def shapes():
    types = [(1, (), 1), (1, (0,), 0)]
    for n in range(2, 9):
        for g in nx.nonisomorphic_trees(n):
            deg = list(dict(g.degree()).values())
            if max(deg) > 4 or n-1+deg.count(1) > 9:
                continue
            c = nx.bipartite.color(g)
            for flip in range(2):
                U = sorted(i for i in g if c[i]^flip)
                V = sorted(set(g)-set(U))
                if flip and len(U)==len(V) and any(c[next(iter(g))]!=c[p[next(iter(g))]]
                    for p in nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter()):
                    continue
                types.append((n,tuple(sum(1<<j for j,v in enumerate(V) if g.has_edge(u,v))
                                      for u in U),len(V)))
    for cs in I.combinations_with_replacement(types,3):
        if sum(t[0] for t in cs)!=14 or sum(len(t[1]) for t in cs)!=7:
            continue
        off=0; rows=[]
        for n,r,k in cs:
            rows.extend(z<<off for z in r); off+=k
        H=tuple((7+i,j) for i,z in enumerate(rows) for j in bits(z))
        assert off==7 and len(H)==11
        yield tuple(c[0] for c in cs),H

ls=[]; ss=[]
for i,j in I.combinations(range(14),2):
    s=(1<<i)|(1<<j); free=F^s; l=free
    while l:
        if 2<=l.bit_count()<=10:
            ls.append(l); ss.append(s)
        l=(l-1)&free
L=np.array(ls,np.int32); S=np.array(ss,np.int32); del ls,ss
R=F^S^L
pc=np.array([i.bit_count() for i in range(F+1)],np.int16)
A=L&127; B=R>>7; SX=S&127; SY=S>>7
MX=(A!=0)&(B!=0); IX=A+128*SX; IY=B+128*SY; SIZE=pc[L]
cross={(u,v): ((L&(1<<u))!=0)&((R&(1<<v))!=0) for u in range(7,14) for v in range(7)}
# Exact seven-row capacitated Hall tests, allowing every possible interface
# degree sequence of four edges with a three-matching.
profiles=np.array([a for a in I.product(range(3),repeat=7)
                   if sum(a)==4 and sum(v!=0 for v in a)>=3],np.int16)
assert len(profiles)==140
sub=np.arange(128,dtype=np.int16)
member=((sub[:,None]>>np.arange(7))&1).astype(np.int16)
total=(3-profiles)@member.T
@functools.lru_cache(None)
def local_sorted(d):
    # For each (P,Q), T=complement(P+Q): forbid P->T. Return minimum
    # interface use by P and maximum use by P, over feasible interiors.
    lo=np.full(16384,99,np.int8); hi=np.full(16384,-1,np.int8)
    d=np.array(d,np.int16)
    for p in range(128):
        for q in range(128):
            if p&q or q.bit_count()>2: continue
            t=127^p^q
            pred=np.array([(127^(1<<j)) & (~p if (t>>j)&1 else 127) for j in range(7)])
            cap=np.minimum(d,pc[sub[:,None]&pred]).sum(axis=1)
            ok=(total<=cap).all(axis=1)
            a=profiles@member[p]
            if p: ok &= a>=3-q.bit_count()
            if ok.any():
                lo[p+128*q]=a[ok].min(); hi[p+128*q]=a[ok].max()
    return lo,hi

@functools.lru_cache(None)
def local(d):
    order=sorted(range(7),key=lambda j:d[j])
    perm=(member[:,order]@(1<<np.arange(7))).astype(np.int32)
    tab=(perm[:,None]*128+perm[None,:]).ravel()
    lo,hi=local_sorted(tuple(d[j] for j in order))
    return lo[tab],hi[tab]

def domains(H):
    groups=[[i for i,e in enumerate(H) if w in e] for w in range(14)]
    lo=[2]*11; hi=[10]*11
    while True:
        old=(lo[:],hi[:])
        for w,es in enumerate(groups):
            c=8 if len(es)==1 else 9
            for i in es:
                if w<7: hi[i]=min(hi[i],1+c-sum(lo[j]-1 for j in es if j!=i))
                else: lo[i]=max(lo[i],11-c+sum(11-hi[j] for j in es if j!=i))
        if any(a>b for a,b in zip(lo,hi)): return [np.empty(0,np.int32)]*11
        if old==(lo,hi): break
    dx=tuple(4-len(es) for es in groups[:7]); dy=tuple(4-len(es) for es in groups[7:])
    lx,hx=local(dx); ly,hy=local(dy)
    x,y=lx[IX].astype(np.int16),ly[IY].astype(np.int16)
    ok=x+y<=4
    ok &= ~MX | ((x==3-pc[SX]) & (y==3-pc[SY]) & (x<=7-pc[B]) & (y<=7-pc[A]))
    for j in range(7):
        if dx[j]==0: ok &= ~MX | ((SX&(1<<j))==0)
        if dy[j]==0: ok &= ~MX | ((SY&(1<<j))==0)
    n=np.zeros(len(L),np.int8)
    for e in H: n+=cross[e]
    ok &= n==1
    return [np.flatnonzero(ok&cross[e]&(SIZE>=lo[i])&(SIZE<=hi[i])).astype(np.int32)
            for i,e in enumerate(H)]

@functools.lru_cache(None)
def pairs(n):
    v=[(a,b) for a in range(1<<n) for b in subsets(((1<<n)-1)^a)]
    a,b=np.array(v,np.int16).T
    return a,b,a|b
def subsets(m):
    s=m
    while True:
        yield s
        if not s: break
        s=(s-1)&m

def pack(H,ds):
    if any(not len(d) for d in ds): return None
    ds=ds[:]; stars=[]
    for w in range(14):
        ids=[i for i,e in enumerate(H) if w in e]
        if len(ids)<2: continue
        fixed={j for i in ids for j in H[i]}
        free=sorted(set(range(14))-fixed); n=len(free)
        c=sum(1<<k for k,j in enumerate(free) if (j<7)==(w<7))
        z=np.arange(16384,dtype=np.int32); p=np.zeros(16384,np.int16)
        for k,j in enumerate(free): p|=(((z>>j)&1)<<k).astype(np.int16)
        stars.append((ids,L if w<7 else R,n,p,pc[np.arange(1<<n)&c],2+len(ids)))
    while True:
        change=False
        for ids,shore,n,p,cost,cap in stars:
            masks=[p[shore[ds[i]]] for i in ids]
            tabs=[]
            for m in masks:
                tab=np.zeros(1<<n,bool); tab[m]=True; tabs.append(tab)
            for k,i in enumerate(ids):
                rest=[v for j,v in enumerate(tabs) if j!=k]
                tab=rest[0]
                for v in rest[1:]:
                    a,b,u=pairs(n); nxt=np.zeros_like(tab); nxt[u[tab[a]&v[b]]]=True; tab=nxt
                mn=np.where(tab,cost,99).astype(np.int16)
                for j in range(n):
                    h=1<<j; t=mn.reshape(-1,2*h)
                    np.minimum(t[:,h:],t[:,:h],out=t[:,h:])
                keep=mn[((1<<n)-1)^masks[k]]+cost[masks[k]]<=cap
                if not keep.any(): return None
                if not keep.all(): ds[i]=ds[i][keep]; change=True
        if not change: return ds

def sat(H,ds,mixed,budget):
    # A chosen cut implies two chosen local states; their indicators
    # enforce all forbidden interior/interface arcs on one graph.
    v=IDPool(); cn=[]; new=v.id
    E={(u,w):new() for u in range(14) for w in range(14)
       if u!=w and not (u>=7 and w<7)}
    def exact(z,k):
        if k<0 or k>len(z): cn.append([])
        elif k==0: cn.extend([[-j] for j in z])
        elif k==len(z): cn.extend([[j] for j in z])
        else: cn.extend(CardEnc.equals(z,bound=k,vpool=v,encoding=1).clauses)
    for u in range(14):
        exact([a for (i,j),a in E.items() if i==u],(3 if u<7 else 4)-sum(i==u for i,j in H))
        exact([a for (i,j),a in E.items() if j==u],(4 if u<7 else 3)-sum(j==u for i,j in H))
    # No vertex cover of size <=2 on the interface.
    for i,j in I.combinations(range(14),2):
        cn.append([a for (u,w),a in E.items() if u<7<=w and not {u,w}&{i,j}])
    lstar=C.defaultdict(list); rstar=C.defaultdict(list); mixed_choices=[]
    for ei,d in enumerate(ds):
        ell=[new() for _ in range(14)]; rho=[new() for _ in range(14)]
        for j in range(14):
            lstar[H[ei][1],j].append(ell[j]); rstar[H[ei][0],j].append(rho[j])
        for (u,w),a in E.items(): cn.append([-ell[u],-rho[w],-a])
        modes=[{},{}]; picks=[]
        for idx in d:
            states=[]
            for side,(P,Q) in enumerate(((int(A[idx]),int(SX[idx])),(int(B[idx]),int(SY[idx])))):
                key=P,Q; cache=modes[side]
                if key not in cache:
                    z=cache[key]=new()
                    near,far=(ell,rho) if not side else (rho,ell)
                    for j in bits(P): cn.append([-z,near[7*side+j]])
                    for j in bits(127^P^Q): cn.append([-z,far[7*side+j]])
                states.append(cache[key])
            z=new(); picks.append(z)
            for j in states: cn.append([-z,j])
            if mixed and MX[idx]: mixed_choices.append(z)
        cn.append(picks)
    if mixed: cn.append(mixed_choices)
    for g in (lstar,rstar):
        for z in g.values():
            cn.extend([[-a,-b] for a,b in I.combinations(z,2)])
    seps=[sum(1<<j for j in J) for k in range(3) for J in I.combinations(range(14),k)]
    with Solver(name='cadical195',bootstrap_with=cn) as sol:
        used=sol.accum_stats()['conflicts']
        while True:
            left=budget-(sol.accum_stats()['conflicts']-used)
            if left<=0: return 'UNKNOWN'
            sol.conf_budget(left)
            ans=sol.solve_limited()
            if ans is not True: return 'UNSAT' if ans is False else 'UNKNOWN'
            pos=set(sol.get_model())
            rows=[0]*14
            for u,w in H: rows[u]|=1<<w
            for (u,w),a in E.items():
                if a in pos: rows[u]|=1<<w
            def reach(rows,free,one):
                seen=one; todo=one
                while todo:
                    t=todo&-todo; todo-=t
                    add=rows[t.bit_length()-1]&free&~seen
                    seen|=add; todo|=add
                return seen
            bad=set()
            for s in seps:
                f=F^s
                for j in bits(f):
                    l=reach(rows,f,1<<j)
                    if l!=f: bad.add((l,f^l))
            if bad:
                for l,r in bad:
                    sol.add_clause([a for (u,w),a in E.items() if (l>>u)&1 and (r>>w)&1])
                continue
            cert=[]
            for u,w in H:
                rows[u]^=1<<w
                c=next(((s,reach(rows,F^s,1<<u)) for s in seps if not(s&((1<<u)|(1<<w)))
                        and not(reach(rows,F^s,1<<u)&(1<<w))),None)
                rows[u]^=1<<w
                assert c is not None
                cert.append(c)
            print("COUNTEREXAMPLE rows",rows,"heavy",H,"(separator,L)",cert,"deletions",len(seps),flush=True)
            return 'SAT'

work=[]; stats=C.Counter(); digest=hashlib.sha256()
for i,(orders,H) in enumerate(shapes()):
    ds=domains(H)
    for name in ('pure','mixed'):
        d=pack(H,[s[~MX[s]] for s in ds] if name=='pure' else ds)
        if d is None or (name=='mixed' and not any(MX[z].any() for z in d)):
            stats[name,'pruned']+=1; continue
        work.append((sum(map(len,d)),i,name,orders,H,d))
        stats[name,'survives']+=1
        digest.update(repr((i,H,name)).encode())
        for s in d: digest.update(s.astype('<i4').tobytes()+b';')
print("filter seconds",round(time.monotonic()-start,1),"cuts",len(L),"stats",dict(stats),
      "digest",digest.hexdigest(),flush=True)
for nm in ('pure','mixed'):
    z=sorted((n,i,o) for n,i,name,o,H,d in work if nm==name)
    print(nm,"domain totals/shape/orders, smallest and largest",z[:8],z[-1:],flush=True)
results=C.Counter(); done=C.defaultdict(list)
for n,i,nm,o,H,d in sorted(work,key=lambda z:z[:3]):
    if time.monotonic()-start>255: break
    if n>65000: continue
    res=sat(H,d,nm=='mixed',2500)
    results[nm,res]+=1; done[nm,res].append(i)
    if res=='SAT': break
print("joint SAT outcomes",dict(results),"shape indices",dict(done),"seconds",round(time.monotonic()-start,1))
```
