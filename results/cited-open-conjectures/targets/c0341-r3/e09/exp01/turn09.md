```python
import itertools as it
import time
from collections import Counter, deque
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Discharge whole upward families of unit skeletons: only the anchor U is
# pinned. Every other edge, including one outside U becoming a unit, is
# quantified. Impose 5..8 units and the necessary integer-hull tightness.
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
def var(i,x): return 4*i+x
def prep(U):
    dom=[{4} if i in U else {1,2,3,4} for i in range(30)]
    while True:
        old=sum(map(len,dom))
        for c in C:
            if len(c)!=3: continue
            good=[q for q in it.product(*(dom[i] for i in c)) if q not in BAD[3]]
            if not good: return None
            for j,i in enumerate(c): dom[i].intersection_update(q[j] for q in good)
        if sum(map(len,dom))==old: break
    return [tuple(sorted(d)) for d in dom]
def setup(U,dom,s):
    add=s.add_clause; n=120
    for i,ds in enumerate(dom):
        vs=[var(i,x) for x in ds]; add(vs)
        for a,b in it.combinations(vs,2): add([-a,-b])
    un=[var(i,4) for i,ds in enumerate(dom) if 4 in ds and len(ds)>1]
    nu=sum(ds==(4,) for ds in dom)
    for fn,b in ((CardEnc.atleast,5-nu),(CardEnc.atmost,8-nu)):
        if fn==CardEnc.atleast and b<=0: continue
        enc=fn(lits=un,bound=b,top_id=n,encoding=EncType.seqcounter)
        n=max(n,enc.nv)
        for cl in enc.clauses: add(cl)
    why=[[] for _ in E]
    for c in C:
        for ps,t in ((BAD[len(c)],False),(TIGHT[len(c)],True)):
            for q in sorted(ps):
                if any(x not in dom[i] for i,x in zip(c,q)): continue
                vs=[var(i,x) for i,x in zip(c,q) if len(dom[i])>1]
                if not t: add([-v for v in vs]); continue
                r=[i for i,x in zip(c,q) if x in (2,3)]
                if r:
                    n+=1
                    for v in vs: add([-n,v])
                    for i in r: why[i].append(n)
    for i,ds in enumerate(dom):
        if any(x in (2,3) for x in ds):
            add([var(i,x) for x in ds if x in (1,4)]+why[i])
    for f in AUT:
        if {f[i] for i in U}!=set(U): continue
        pref=[]
        for i,j in enumerate(f):
            if i==j or len(dom[i])==1: continue
            assert dom[i]==dom[j]
            for a,b in it.combinations(dom[i],2): add(pref+[-var(i,b),-var(j,a)])
            n+=1
            for a in dom[i]: add(pref+[-var(i,a),-var(j,a),n])
            pref=[-n]
    fits={}
    for i,ds in enumerate(dom):
        for d in range(4):
            allowed=[var(i,x) for x in ds if x-1<=d<=x]
            if len(allowed)==len(ds): fits[i,d]=0
            elif not allowed: fits[i,d]=None
            elif len(allowed)==1: fits[i,d]=allowed[0]
            else:
                n+=1; fits[i,d]=n; add([-n]+allowed)
                for v in allowed: add([-v,n])
    return n,fits

M=np.array([a for a in range(128) if a.bit_count()==3],dtype=np.uint8)
D=np.array([[3-(a&b).bit_count() for b in range(128)] for a in range(128)],dtype=np.int8)
def envelopes(dom):
    ds=np.full((24,24),1000,dtype=int); np.fill_diagonal(ds,0)
    for (u,v),q in zip(E,dom):
        for t in (0,1):
            for parity,L in enumerate((2*max(q),9-2*min(q))):
                a=2*u+t; b=2*v+(t^parity); ds[a,b]=ds[b,a]=L
    for k in range(24): ds=np.minimum(ds,ds[:,k,None]+ds[k,None,:])
    lo=np.maximum(0,3-ds[::2,1::2]//2); hi=np.minimum(3,ds[::2,::2]//2)
    return lo,hi
def bags(lo,hi):
    nb=[sum(1<<v for v in G[u]) for u in range(12)]
    est={}; best={4095:(0,())}
    ratio={(a,b):sum(1 for m in M.tolist() if a<=3-(m&7).bit_count()<=b)/35
           for a in range(4) for b in range(a,4)}
    def estimate(mask):
        if mask not in est:
            vs=[v for v in range(12) if mask>>v&1]
            x=35**len(vs)/5040
            for u,v in it.combinations(vs,2): x*=ratio[int(lo[u,v]),int(hi[u,v])]
            est[mask]=max(1,x)
        return est[mask]
    def border(done,u):
        active=1<<u; seen=0; boundary=0
        while active:
            b=active&-active; active-=b; x=b.bit_length()-1
            if seen&b: continue
            seen|=b; boundary|=nb[x]; active|=nb[x]&done&~seen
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
def bagrows(vs,lo,hi):
    vs=set(vs); order=[]; a=np.empty((1,0),dtype=np.uint8); eq=np.array([63],dtype=np.uint8)
    def score(u,v): return 35-sum(1 for m in M.tolist() if lo[u,v]<=3-(m&7).bit_count()<=hi[u,v])
    while vs:
        u=max(vs,key=lambda v:(sum(score(v,w) for w in order),sum(score(v,w) for w in vs if w!=v),-v))
        pins=[(j,lo[u,v],hi[u,v]) for j,v in enumerate(order) if lo[u,v] or hi[u,v]<3]
        blocks=[]; alleq=[]
        for b in M.tolist():
            keep=(eq&((~b)&(b>>1)&63))==0
            for j,l,h in pins:
                d=D[b,a[:,j]]; keep&=(d>=l)&(d<=h)
            if np.any(keep):
                blocks.append(np.column_stack((a[keep],np.full(keep.sum(),b,dtype=np.uint8))))
                alleq.append(eq[keep]&(~(b^(b>>1))&63))
        if not blocks: return order+[u]+sorted(vs-{u}),np.empty((0,len(order)+len(vs)),dtype=np.uint8)
        a=np.concatenate(blocks); eq=np.concatenate(alleq); order.append(u); vs.remove(u)
        if len(a)>1800000: raise OverflowError("bag row limit")
    return order,a
def keys(a,js):
    assert len(js)<=8
    cols=np.zeros((len(a),7),dtype=np.uint8); bits=np.arange(7,dtype=np.uint8)
    for j in js: cols=(cols<<1)|((a[:,j,None]>>bits)&1)
    cols.sort(axis=1); key=np.zeros(len(a),dtype=np.int64)
    for c in cols.T: key=(key<<len(js))|c
    return key
def compile_dp(dom,s,n,fits):
    lo,hi=envelopes(dom); order,B=bags(lo,hi); kids={u:[] for u in order}
    for u in order:
        if B[u]: kids[min(B[u],key=order.index)].append(u)
    states={}; arcs=0; nr=0
    for u in order:
        vs,a=bagrows((u,)+B[u],lo,hi); col={v:j for j,v in enumerate(vs)}; nr+=len(a)
        key=keys(a,[col[v] for v in B[u]]); ks,inverse=np.unique(key,return_inverse=True)
        states[u]=(ks,n+1); par=inverse+n+1; n+=len(ks)
        if not B[u]:
            assert len(ks)==1
            s.add_clause([-int(par[0])])
        cols=[par.astype(np.int32)]; usable=np.ones(len(a),dtype=bool)
        for ch in kids[u]:
            k=keys(a,[col[v] for v in B[ch]]); kk,first=states[ch]
            at=np.searchsorted(kk,k); found=at<len(kk)
            if len(kk): found&=kk[np.minimum(at,len(kk)-1)]==k
            usable&=found; cols.append((-first-at).astype(np.int32))
        for v in B[u]:
            i=ix.get(tuple(sorted((u,v))))
            if i is None: continue
            f=np.array([-(fits[i,d] or 0) for d in range(4)],dtype=np.int32)
            ds=D[a[:,col[u]],a[:,col[v]]]
            assert all(fits[i,int(d)] is not None for d in np.unique(ds))
            if np.any(f[ds]): cols.append(f[ds])
        mat=np.unique(np.column_stack(cols)[usable],axis=0)
        for row in mat: s.add_clause([a for a in row.tolist() if a])
        arcs+=len(mat)
    return arcs,nr

def maskcert(p):
    L=M.tolist(); allbits=(1<<35)-1
    R={x:[sum(1<<j for j,b in enumerate(L) if x-1<=3-(a&b).bit_count()<=x) for a in L] for x in range(1,5)}
    adj=[[] for _ in range(12)]
    for i,(u,v) in enumerate(E): adj[u].append((v,R[p[i]])); adj[v].append((u,R[p[i]]))
    def dfs(dom,todo):
        if not todo: return tuple(L[x.bit_length()-1] for x in dom)
        u=min(todo,key=lambda v:dom[v].bit_count()); cand=dom[u]
        while cand:
            b=cand&-cand; cand-=b; j=b.bit_length()-1
            q=dom.copy(); q[u]=b
            for v,rows in adj[u]:
                q[v]&=rows[j]
                if not q[v]: break
            else:
                sol=dfs(q,todo-{u})
                if sol is not None: return sol
    dom=[allbits]*12; dom[0]=1
    return dfs(dom,set(range(12)))
def profile(model,dom):
    m=set(model)
    return tuple(next(x for x in ds if var(i,x) in m) for i,ds in enumerate(dom))

# Three-edge connected anchors are few, but a single such orbit can cover
# many thousands of different 5..8-unit skeletons. Try the common ones first.
anchors=set()
for U in it.combinations(range(30),3):
    g=nx.Graph(); g.add_edges_from(E[i] for i in U)
    if nx.is_connected(g) and nx.is_bipartite(g): anchors.add(canon(U))
anchors=sorted(anchors,key=lambda U:(-len({tuple(sorted(f[i] for i in U)) for f in AUT}),U))
print("three-edge connected unit anchors",anchors,flush=True)
t0=time.monotonic(); done=[]; unresolved=[]; fail=None
for U in anchors:
    if time.monotonic()-t0>220: break
    start=time.monotonic(); dom=prep(U)
    if dom is None: done.append(U); continue
    with Solver(name="cadical195") as s:
        n,fits=setup(U,dom,s)
        if not s.solve(): done.append(U); continue
        pp=profile(s.get_model(),dom)
        assert valid(pp) and 5<=pp.count(4)<=8
        try: arcs,rows=compile_dp(dom,s,n,fits)
        except OverflowError as err:
            unresolved.append(U); print(U,str(err),flush=True); continue
        if not done:
            terminal=maskcert(pp)
            assert s.solve(assumptions=[var(i,x) for i,x in enumerate(pp)])==(terminal is None)
        s.conf_budget(180000); result=s.solve_limited()
        if result is False: done.append(U)
        elif result is None: unresolved.append(U)
        else:
            p=profile(s.get_model(),dom); assert valid(p) and maskcert(p) is None
            fail=(U,''.join(map(str,p)))
        print("anchor",U,"UNSAT" if result is False else "budget" if result is None else "unscaled failure",
              "arcs",arcs,"rows",rows,"seconds",round(time.monotonic()-start,1),flush=True)
    if fail: break
print("universal exclusions",done,"incomplete",unresolved,"unscaled failure needing LP",fail,
      "elapsed",round(time.monotonic()-t0,1),flush=True)
```
