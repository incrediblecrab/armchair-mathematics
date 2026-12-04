```python
import itertools as it
import time
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

# Compile the terminal-mask feasibility test itself, rather than learning
# one coloring at a time. A bag state is an S7 orbit of boundary masks.
# A Horn implication for every possible center mask forces the parent
# state when the incident labels fit and all child states are available.
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
def ei(a,b): return ix[tuple(sorted((a,b)))]
AUT=[tuple(ei(f[u],f[v]) for u,v in E)
     for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
def canon(U): return min(tuple(sorted(f[i] for i in U)) for f in AUT)
def induced(s,path):
    for v in G[path[-1]]:
        if v<=s or v in path or any(v in G[w] for w in path[1:-1]): continue
        q=path+[v]
        if len(q)>=3 and v in G[s]:
            if q[1]<v: yield tuple(ei(a,b) for a,b in zip(q,q[1:]+q[:1]))
        else: yield from induced(s,q)
C=sorted(c for s in range(12) for c in induced(s,[s]))
def patterns(n,t):
    out=set()
    for div in it.combinations(range(1,t),n-1):
        a=(0,)+div+(t,)
        ls=[y-x for x,y in zip(a,a[1:])]
        if max(ls)<=8: out.add(tuple((9-x)//2 if x%2 else x//2 for x in ls))
    return out
BAD={n:set().union(*(patterns(n,t) for t in (3,5,7) if t>=n)) for n in set(map(len,C))}
TIGHT={n:patterns(n,9)-BAD[n] for n in BAD}
def valid(p):
    return min(p)>=1 and max(p)<=4 and all(tuple(p[i] for i in c) not in BAD[len(c)] for c in C)
def var(i,x): return 3*i+x
def base(U,s):
    add=s.add_clause; n=90
    for i in range(30):
        if i not in U:
            vs=[var(i,x) for x in (1,2,3)]; add(vs)
            for x,y in it.combinations(vs,2): add([-x,-y])
    why=[[] for _ in E]
    for c in C:
        for ps,t in ((BAD[len(c)],False),(TIGHT[len(c)],True)):
            for q in sorted(ps):
                if any((i in U)!=(x==4) for i,x in zip(c,q)): continue
                vs=[var(i,x) for i,x in zip(c,q) if i not in U]
                if not t: add([-v for v in vs]); continue
                r=[i for i,x in zip(c,q) if x in (2,3)]
                if r:
                    n+=1
                    for v in vs: add([-n,v])
                    for i in r: why[i].append(n)
    for i in range(30):
        if i not in U: add([var(i,1)]+why[i])
    return n

M=np.array([a for a in range(128) if a.bit_count()==3],dtype=np.uint8)
D=np.array([[3-(a&b).bit_count() for b in range(128)] for a in range(128)],dtype=np.int8)
edgesets={tuple(sorted(e)):i for i,e in enumerate(E)}
def unit(U,a,b): return edgesets.get(tuple(sorted((a,b)))) in U
def bags(U):
    # Subset DP: the filled neighbors of u depend only on the already
    # eliminated set. Penalize configurations rather than just bag width.
    nb=[sum(1<<v for v in G[u]) for u in range(12)]
    est={}; best={4095:(0,())}
    def estimate(mask):
        if mask not in est:
            vs=[v for v in range(12) if mask>>v&1]
            m=sum(unit(U,u,v) for u,v in it.combinations(vs,2))
            est[mask]=max(1,35**len(vs)*(4/35)**m/5040)
        return est[mask]
    def border(done,u):
        active=1<<u; seen=0; boundary=0
        while active:
            b=active&-active; active-=b; x=b.bit_length()-1
            if seen&b: continue
            seen|=b; boundary|=nb[x]
            active|=nb[x]&done&~seen
        return boundary&~done&~(1<<u)
    for done in range(4094,-1,-1):
        opts=[]
        for u in range(12):
            if done>>u&1: continue
            z=done|1<<u; b=border(done,u); w,order=best[z]
            opts.append((w+estimate(b|1<<u),(u,)+order))
        best[done]=min(opts)
    order=best[0][1]; done=0; B={}
    for u in order:
        b=border(done,u); B[u]=tuple(v for v in range(12) if b>>v&1); done|=1<<u
    return order,B

def bagrows(vs,U):
    vs=set(vs); order=[]; a=np.empty((1,0),dtype=np.uint8)
    eq=np.array([63],dtype=np.uint8)
    while vs:
        u=max(vs,key=lambda v:(sum(unit(U,v,w) for w in order),
                               sum(unit(U,v,w) for w in vs if w!=v),-v))
        pins=[j for j,v in enumerate(order) if unit(U,u,v)]
        blocks=[]; alleq=[]
        for b in M.tolist():
            keep=(eq&((~b)&(b>>1)&63))==0
            for j in pins: keep&=(a[:,j]&b)==0
            if not np.any(keep): continue
            blocks.append(np.column_stack((a[keep],np.full(keep.sum(),b,dtype=np.uint8))))
            alleq.append(eq[keep]&(~(b^(b>>1))&63))
        if not blocks: return order+[u]+sorted(vs-{u}),np.empty((0,len(order)+len(vs)),dtype=np.uint8)
        a=np.concatenate(blocks); eq=np.concatenate(alleq); order.append(u); vs.remove(u)
    return order,a

def keys(a,js):
    # Each sorted column is a bit pattern on the requested boundary.
    if not js: return np.zeros(len(a),dtype=np.int64)
    cols=np.zeros((len(a),7),dtype=np.uint8)
    bits=np.arange(7,dtype=np.uint8)
    for j in js: cols=(cols<<1)|((a[:,j,None]>>bits)&1)
    cols.sort(axis=1)
    key=np.zeros(len(a),dtype=np.int64)
    for c in cols.T: key=(key<<len(js))|c
    return key

def compile_dp(U,s,n):
    order,B=bags(U); kids={u:[] for u in order}
    for u in order:
        if B[u]: kids[min(B[u],key=order.index)].append(u)
    states={}; arcs=0; rows=0
    for u in order:
        vs,a=bagrows((u,)+B[u],U); col={v:j for j,v in enumerate(vs)}
        rows+=len(a)
        key=keys(a,[col[v] for v in B[u]])
        ks,inverse=np.unique(key,return_inverse=True)
        states[u]=(ks,n+1)
        par=inverse+n+1; n+=len(ks)
        if not B[u]:
            assert len(ks)==1
            s.add_clause([-int(par[0])])
        cols=[par]
        for child in kids[u]:
            k=keys(a,[col[v] for v in B[child]])
            kk,first=states[child]
            at=np.searchsorted(kk,k)
            # Some boundary assignments may have no extension even before
            # any nonunit labels are imposed. Such a child cannot fire.
            found=(at<len(kk))
            if len(kk): found&=kk[np.minimum(at,len(kk)-1)]==k
            cols.append(np.where(found,-first-at,0))
        ed=[]
        for v in B[u]:
            i=edgesets.get(tuple(sorted((u,v))))
            if i is not None and i not in U:
                ed.append(i); cols.append(D[a[:,col[u]],a[:,col[v]]])
        mat=np.unique(np.column_stack(cols),axis=0)
        memo={}
        for row in mat.tolist():
            k=1+len(kids[u]); head=row[:k]
            if 0 in head: continue
            key=tuple(row[k:])
            tail=memo.get(key)
            if tail is None:
                tail=[var(i,x) for i,d in zip(ed,key) for x in (1,2,3) if not x-1<=d<=x]
                memo[key]=tail
            s.add_clause(head+tail); arcs+=1
    return n,arcs,rows,max(map(len,B.values()))

def getprofile(U,model):
    pos=set(model)
    return tuple(4 if i in U else next(x for x in (1,2,3) if var(i,x) in pos) for i in range(30))
def verify_unscaled(p):
    dom=set(M.tolist())
    def search(given):
        if len(given)==12: return tuple(given[i] for i in range(12))
        opts=[]
        for u in range(12):
            if u in given: continue
            cand=[m for m in dom if all(p[ei(u,v)]-1<=3-(m&given[v]).bit_count()<=p[ei(u,v)]
                                      for v in G[u] if v in given)]
            opts.append((len(cand),u,cand))
        _,u,cand=min(opts)
        for z in cand:
            given[u]=z; sol=search(given); del given[u]
            if sol is not None: return sol
    return search({0:7})

# A genuine complementary-slice obstruction: five-cycle 4,4,4,3,3.
# Add unit edges in different orbits; none of the other edges is pinned.
pents=[]
def walks(q):
    if len(q)==5:
        if q[0] in G[q[-1]]: yield q
        return
    for v in sorted(G[q[-1]]):
        if v not in q: yield from walks(q+[v])
for q in walks([0]):
    c=tuple(ei(u,v) for u,v in zip(q,q[1:]+q[:1]))
    pents.extend(it.combinations(c,3))
import random
rng=random.Random(92173); workload={}
for nunit in (5,6,7,8):
    work=set()
    while len(work)<36:
        core=rng.choice(pents)
        U=set(core)|set(rng.sample([i for i in range(30) if i not in core],nunit-3))
        g=nx.Graph(); g.add_edges_from(E[i] for i in U)
        if nx.is_bipartite(g): work.add(canon(U))
    workload[nunit]=sorted(work)
t0=time.monotonic(); stats={n:Counter() for n in workload}; failure=None; sample=None
for jj in range(36):
    for nunit in (5,6,7,8):
        if time.monotonic()-t0>235 or failure: break
        U=frozenset(workload[nunit][jj]); st=stats[nunit]
        with Solver(name="cadical195") as s:
            n=base(U,s)
            # Cross-check satisfiable profiles BEFORE installing the Horn circuit.
            if not s.solve(): st["no_tight_model"]+=1; continue
            pp=getprofile(U,s.get_model()); assert valid(pp)
            n,arcs,rows,width=compile_dp(U,s,n)
            if sample is None:
                m=verify_unscaled(pp)
                res=s.solve(assumptions=[var(i,x) for i,x in enumerate(pp) if x!=4])
                assert res==(m is None)
                sample=(tuple(sorted(U)),''.join(map(str,pp)),m,arcs,rows,width)
                print("independent circuit cross-check",sample,flush=True)
            s.conf_budget(30000)
            res=s.solve_limited()
            st["horn_arcs"]+=arcs; st["orbits_examined"]+=rows
            if res is False: st["EXHAUSTED"]+=1
            elif res is None: st["conflict_limit"]+=1
            else:
                p=getprofile(U,s.get_model()); assert valid(p)
                m=verify_unscaled(p)
                assert m is None,("bad Horn compilation",p,m)
                failure=(tuple(sorted(U)),''.join(map(str,p)))
    if jj in (0,2,5,11,23,35) or time.monotonic()-t0>235 or failure:
        print("batch",jj+1,{n:dict(st) for n,st in stats.items()},
              "elapsed",round(time.monotonic()-t0,1),flush=True)
    if time.monotonic()-t0>235 or failure: break
print("independently verified unscaled failure needing fractional LP",failure,flush=True)
```
