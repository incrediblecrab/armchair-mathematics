```python
import itertools as it
import time
from collections import Counter, defaultdict
import networkx as nx
import numpy as np
from pysat.solvers import Solver

# Complete the subtest needed for global cut pruning: a cut can give
# p-delta with no zero labels at all. In that case the residual core
# still has 12 vertices, so a small-contraction theorem does not suffice.
# A failure of the fair-component-bit residual certificate must have
# either FIVE consecutive unit edges, or a pentagon with four unit
# edges and a closing label 2. These anchors need not be induced.
start=time.monotonic()
G=nx.icosahedral_graph()
def numbered(g):
    return nx.relabel_nodes(g,{v:i for i,v in enumerate(sorted(g))},copy=True)
def shrink(g,u,v):
    h=nx.Graph(); h.add_nodes_from(w for w in g if w!=v)
    for a,b in g.edges():
        x=u if a==v else a; y=u if b==v else b
        if x!=y: h.add_edge(x,y)
    return numbered(h)
layers={12:[numbered(G)]}
for n in (11,10):
    buckets=defaultdict(list)
    for g in layers[n+1]:
        for u,v in g.edges():
            h=shrink(g,u,v); k=tuple(sorted(dict(h.degree()).values()))
            if not any(nx.is_isomorphic(j,h) for j in buckets[k]): buckets[k].append(h)
    layers[n]=[g for b in buckets.values() for g in b]
def pats(n,t):
    out=set()
    for sep in it.combinations(range(1,t),n-1):
        a=(0,)+sep+(t,); ls=[y-x for x,y in zip(a,a[1:])]
        if max(ls)<=6: out.add(tuple((7-x)//2 if x%2 else x//2 for x in ls))
    return out
bad={n:set().union(*(pats(n,t) for t in (3,5))) for n in range(3,8)}
tight={n:pats(n,7)-bad[n] for n in bad}
M=[m for m in range(32) if m.bit_count()==2]
D=np.array([[2-(a&b).bit_count() for b in range(32)] for a in range(32)],dtype=np.int8)
ratio={(l,h):sum(l<=D[3,m]<=h for m in M)/10 for l in range(3) for h in range(l,3)}
def keys(a,js):
    assert len(js)<=8
    cols=np.zeros((len(a),5),dtype=np.uint8)
    for j in js: cols=(cols<<1)|((a[:,j,None]>>np.arange(5,dtype=np.uint8))&1)
    cols.sort(axis=1); out=np.zeros(len(a),dtype=np.int64)
    for c in cols.T: out=(out<<len(js))|c
    return out

class Core:
    def __init__(self,g):
        self.g=g; self.n=len(g)
        self.E=E=sorted(tuple(sorted(e)) for e in g.edges())
        self.ix=ix={e:i for i,e in enumerate(E)}
        def ei(u,v): return ix[tuple(sorted((u,v)))]
        def walk(q):
            for v in g[q[-1]]:
                if v<=q[0] or v in q or any(v in g[w] for w in q[1:-1]): continue
                r=q+[v]
                if len(r)>=3 and v in g[r[0]]:
                    if r[1]<v: yield tuple(ei(a,b) for a,b in zip(r,r[1:]+r[:1]))
                elif len(r)<7: yield from walk(r)
        self.C=[c for u in g for c in walk([u])]
        fs=[tuple(ei(f[u],f[v]) for u,v in E) for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
        self.short=sorted({min(tuple(sorted((f[ei(a,b)],f[ei(b,c)],f[ei(c,d)]))) for f in fs)
                           for b,c in E for a in g[b] for d in g[c] if len({a,b,c,d})==4})
        raw=set()
        def path(q):
            if len(q)==5 and q[0]<q[-1] and q[-1] in g[q[0]]:
                raw.add(tuple(sorted([(ei(a,b),3) for a,b in zip(q,q[1:])]+[(ei(q[0],q[-1]),2)])))
            if len(q)==6:
                if q[0]<q[-1]: raw.add(tuple(sorted((ei(a,b),3) for a,b in zip(q,q[1:]))))
                return
            for v in g[q[-1]]:
                if v not in q: path(q+[v])
        for u in g: path([u])
        seen=set(); self.strong=[]
        for r in sorted(raw):
            if r in seen: continue
            seen.update(tuple(sorted((f[i],x) for i,x in r)) for f in fs)
            self.strong.append(r)
        self.U0=2*np.array([u for u,v in E]); self.V0=2*np.array([v for u,v in E])
        # Prepare a bank of elimination orders once, then select the
        # cheapest for each seed using exact boundary range restrictions.
        import random
        rng=random.Random(87421)
        plans={}; allbags=set()
        for trial in range(200):
            order=[]; gg=g.copy()
            while gg:
                u=min(gg,key=lambda w:(len(gg[w]),sum(not gg.has_edge(a,b) for a,b in it.combinations(gg[w],2)),rng.random()))
                order.append(u); ns=list(gg[u]); gg.add_edges_from(it.combinations(ns,2)); gg.remove_node(u)
            order=tuple(order)
            if order in plans: continue
            B={}; ch={u:[] for u in order}; gg=g.copy(); bagset=[]
            for u in order:
                ns=tuple(sorted(gg[u])); B[u]=ns
                if ns: ch[min(ns,key=order.index)].append(u)
                gg.add_edges_from(it.combinations(ns,2)); gg.remove_node(u)
                k=tuple(sorted((u,)+ns)); bagset.append(k); allbags.add(k)
            plans[order]=(B,ch,bagset)
        bags=sorted(allbags); ixbag={s:i for i,s in enumerate(bags)}
        pairs=list(it.combinations(range(self.n),2))
        self.ii,self.jj=np.array(pairs).T
        self.pairin=np.array([[a in b and c in b for a,c in pairs] for b in bags],dtype=bool)
        self.basecost=np.array([10.**len(b)/120 for b in bags])
        self.plans=[(o,B,ch) for o,(B,ch,bb) in plans.items()]
        self.bb=np.array([[ixbag[b] for b in bb] for B,ch,bb in plans.values()])
    def bounds(self,seed):
        forced=dict(seed); m=len(self.E); n=self.n; u=self.U0; v=self.V0
        lo=np.array([forced.get(i,1) for i in range(m)])
        hi=np.array([forced.get(i,3) for i in range(m)])
        while True:
            d=np.full((2*n,2*n),999,dtype=np.int16); np.fill_diagonal(d,0)
            for s in (0,1):
                for b,L in enumerate((2*hi,7-2*lo)):
                    a=u+s; c=v+(s^b); d[a,c]=d[c,a]=L
            for k in range(2*n): d=np.minimum(d,d[:,k,None]+d[k,None,:])
            if min(d[::2,1::2].diagonal())<7: return
            ll=np.maximum(lo,(7-d[u,v+1])//2); hh=np.minimum(hi,d[u,v]//2)
            if np.any(ll>hh): return
            if np.array_equal(ll,lo) and np.array_equal(hh,hi):
                return [tuple(range(int(a),int(b)+1)) for a,b in zip(lo,hi)],np.maximum(0,2-d[::2,1::2]//2),np.minimum(2,d[::2,::2]//2)
            lo,hi=ll,hh
    def run(self,seed,budget,do_split):
        res=self.bounds(seed)
        if res is None: return False,0,None
        dom,l,h=res
        mult=np.array([ratio[int(a),int(b)] for a,b in zip(l[self.ii,self.jj],h[self.ii,self.jj])])
        cost=np.maximum(1,self.basecost*np.where(self.pairin,mult,1.).prod(axis=1))
        order,B,ch=self.plans[np.argmin(cost[self.bb].sum(axis=1))]
        def var(i,x): return 3*i+x
        with Solver(name="cadical195") as s:
            add=s.add_clause; n=3*len(dom); wh=[[] for _ in dom]; fits={}
            for i,ds in enumerate(dom):
                vs=[var(i,x) for x in ds]; add(vs)
                for a,c in it.combinations(vs,2): add([-a,-c])
                for d in range(3):
                    ok=[var(i,x) for x in ds if x-1<=d<=x]
                    if not ok: fits[i,d]=None
                    elif len(ok)==len(ds): fits[i,d]=0
                    elif len(ok)==1: fits[i,d]=ok[0]
                    else:
                        n+=1; fits[i,d]=n; add([-n]+ok)
                        for a in ok: add([-a,n])
            for c in self.C:
                for ps,t in ((bad[len(c)],False),(tight[len(c)],True)):
                    for q in ps:
                        if any(x not in dom[i] for i,x in zip(c,q)): continue
                        vs=[var(i,x) for i,x in zip(c,q) if len(dom[i])>1]
                        if not t: add([-a for a in vs]); continue
                        mid=[i for i,x in zip(c,q) if x==2]
                        if mid:
                            n+=1
                            for a in vs: add([-n,a])
                            for i in mid: wh[i].append(n)
            for i,ds in enumerate(dom):
                if 2 in ds: add([var(i,x) for x in ds if x!=2]+wh[i])
            # Guess an odd signed Eulerian subgraph of fair-slice cost
            # at most 1. Cost-zero choices are precisely odd q=3 edges;
            # even q=1 and odd q=2 are the possible cost-one choices.
            # This removes all profiles with a direct fractional certificate.
            inc=[[] for _ in range(self.n)]; odd=[]; weak=[]
            for i,((u,v),ds) in enumerate(zip(self.E,dom)):
                fl=[]
                for x,b,w in ((3,1,0),(1,0,1),(2,1,1)):
                    if x not in ds: continue
                    n+=1; a=n; fl.append(a); add([-a,var(i,x)])
                    inc[u].append(a); inc[v].append(a)
                    if b: odd.append(a)
                    if w: weak.append(a)
            if weak:
                prev=0
                for a in weak:
                    if prev: add([-prev,-a])
                    n+=1; add([-a,n])
                    if prev: add([-prev,n])
                    prev=n
            for lits,bit in [(z,0) for z in inc]+[(odd,1)]:
                if not lits:
                    if bit: add([])
                    continue
                a=lits[0]
                for b in lits[1:]:
                    n+=1
                    for x,y in it.product((0,1),repeat=2):
                        add([(-a if x else a),(-b if y else b),(n if x^y else -n)])
                    a=n
                add([a if bit else -a])
            arcs=0; states={}
            for u in order:
                left=set((u,)+B[u]); seq=[]; a=np.empty((1,0),dtype=np.uint8); eq=np.array([15],dtype=np.uint8)
                while left:
                    def score(v):
                        return (sum(1-ratio[int(l[v,w]),int(h[v,w])] for w in seq),
                                sum(1-ratio[int(l[v,w]),int(h[v,w])] for w in left if v!=w),-v)
                    v=max(left,key=score); blocks=[]; ties=[]
                    pins=[(j,l[v,w],h[v,w]) for j,w in enumerate(seq) if l[v,w] or h[v,w]<2]
                    for m in M:
                        keep=(eq&((~m)&(m>>1)&15))==0
                        for j,lo,hi in pins:
                            z=D[m,a[:,j]]; keep&=(lo<=z)&(z<=hi)
                        if np.any(keep):
                            blocks.append(np.column_stack((a[keep],np.full(keep.sum(),m,dtype=np.uint8))))
                            ties.append(eq[keep]&(~(m^(m>>1))&15))
                    if blocks: a=np.concatenate(blocks); eq=np.concatenate(ties)
                    else: a=np.empty((0,len(seq)+1),dtype=np.uint8); eq=np.empty(0,dtype=np.uint8)
                    seq.append(v); left.remove(v)
                col={v:i for i,v in enumerate(seq)}
                ks,inv=np.unique(keys(a,[col[v] for v in B[u]]),return_inverse=True)
                par=inv+n+1; states[u]=ks,n+1; n+=len(ks)
                if not B[u] and len(ks): add([-int(par[0])])
                cols=[par.astype(np.int32)]; usable=np.ones(len(a),dtype=bool)
                for child in ch[u]:
                    k=keys(a,[col[v] for v in B[child]]); kk,f=states[child]
                    at=np.searchsorted(kk,k); found=at<len(kk)
                    if len(kk): found&=kk[np.minimum(at,len(kk)-1)]==k
                    usable&=found; cols.append((-f-at).astype(np.int32))
                for v in B[u]:
                    i=self.ix.get(tuple(sorted((u,v))))
                    if i is None: continue
                    ds=D[a[:,col[u]],a[:,col[v]]]
                    lut=np.array([-(fits[i,d] or 0) for d in range(3)],dtype=np.int32)
                    for d in range(3):
                        if fits[i,d] is None: usable&=ds!=d
                    if np.any(lut[ds]): cols.append(lut[ds])
                mat=np.unique(np.column_stack(cols)[usable],axis=0); arcs+=len(mat)
                for row in mat.tolist(): add([z for z in row if z])
            def solve(ass,depth,lim):
                s.conf_budget(lim); r=s.solve_limited(assumptions=ass)
                if r is not None or not depth or time.monotonic()-start>244: return r
                fixed={i for i,x in seed}|{(a-1)//3 for a in ass}
                available=[i for i,ds in enumerate(dom) if i not in fixed and len(ds)>1]
                if not available: return None
                def score(i):
                    a,b=self.E[i]
                    return (sum((a in e or b in e) for j,e in enumerate(self.E) if j in fixed),
                            -len(dom[i]),-i)
                i=max(available,key=score); results=[]
                for x in dom[i]:
                    z=solve(ass+[var(i,x)],depth-1,max(1500,lim//2)); results.append(z)
                    if z is True: return True
                return False if all(z is False for z in results) else None
            r=solve([],do_split,budget); w=None
            if r is True:
                pos=set(s.get_model())
                w=tuple(next(x for x in ds if var(i,x) in pos) for i,ds in enumerate(dom))
                assert all(tuple(w[i] for i in c) not in bad[len(c)] for c in self.C)
            return r,arcs,w

old={(10,0):[47,48],(10,3):[92,136],(10,6):[42,112]}
stats=Counter(); finished=[]; pending={}; failure=None
for n,j in list(old)+[(12,0),(11,0)]:
    if time.monotonic()-start>239: break
    k=Core(layers[n][j]); todo=(
        [tuple((i,3) for i in k.short[z]) for z in old[n,j]]
        if (n,j) in old else k.strong)
    print("minor",n,j,"seed orbits to discharge",len(todo),flush=True)
    incomplete=[]; seen=0
    for idx,seed in enumerate(todo):
        if time.monotonic()-start>243: break
        r,arcs,w=k.run(seed,20000 if n==10 else 5000,2 if n==10 else 1)
        seen+=1; stats["arcs"]+=arcs
        if r is False: stats["UNSAT"]+=1
        elif r is None: incomplete.append(idx); stats["limited"]+=1
        else:
            failure=(n,j,k.E,w); break
        if (idx+1)%200==0:
            print("through",idx+1,"limited",len(incomplete),"elapsed",round(time.monotonic()-start,1),flush=True)
    if not incomplete and seen==len(todo) and not failure: finished.append((n,j))
    else: pending[n,j]=(incomplete,seen,len(todo))
    print("minor result",n,j,"visited",seen,"incomplete",len(incomplete),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if failure: break
print("additional fully excluded residual cores",finished,"incomplete (IDs,visited,total)",pending,
      "stats",dict(stats),"residual requiring exact LP",failure,flush=True)
```
