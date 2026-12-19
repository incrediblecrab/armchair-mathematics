```python
import itertools as it
import time
from collections import Counter, defaultdict
import networkx as nx
import numpy as np
from pysat.solvers import Solver

# Strengthen the cut filter on the original integer-hull search.  For a
# cut delta, q=p-delta is a k=2 residual. Contract all q=0 edges. On the
# resulting core, q in {1,2,3}; parallel labels agree by the signed-cycle
# inequalities. A fractional (5:2) residual lifts to fractional (7:3)
# by adding one color to each side of the cut (scaled if necessary).
#
# Test ALL positive residuals on the 12-,11-,10-,9-terminal contraction
# minors, not just individual residuals from the previous search.
#
# Cheap exact residual certificate: empty color of mass 1 plus mass 4
# of fair component bits. Across q=3 edges use opposite signs. Distance
# is 0 or 2 within components and 1 across components. If this fails,
# a q=3 component is nonbipartite, or a q=1 edge joins opposite signs,
# or a q=2 edge joins equal signs. Odd girth 7 implies respectively a
# unit cycle of length >=7, an odd unit path of length >=5, or an even
# unit path of length >=4. Thus a three-edge simple unit path is necessary.

start=time.monotonic()
G=nx.icosahedral_graph()
def numbered(g):
    return nx.relabel_nodes(g,{v:i for i,v in enumerate(sorted(g))},copy=True)
def contract(g,u,v):
    h=nx.Graph()
    h.add_nodes_from(w for w in g if w!=v)
    for a,b in g.edges():
        x=u if a==v else a; y=u if b==v else b
        if x!=y: h.add_edge(x,y)
    return numbered(h)
layers={12:[numbered(G)]}
for n in (11,10,9):
    buckets=defaultdict(list)
    for g in layers[n+1]:
        for u,v in g.edges():
            h=contract(g,u,v)
            sig=tuple(sorted(dict(h.degree()).values()))
            if not any(nx.is_isomorphic(j,h) for j in buckets[sig]):
                buckets[sig].append(h)
    layers[n]=[g for b in buckets.values() for g in b]
print("distinct simple contraction minors", {k:len(v) for k,v in layers.items()},
      "elapsed",round(time.monotonic()-start,1),flush=True)

M=[m for m in range(32) if m.bit_count()==2]
D=np.array([[2-(a&b).bit_count() for b in range(32)] for a in range(32)],dtype=np.int8)
ratio={(l,h):sum(l<=D[3,m]<=h for m in M)/10 for l in range(3) for h in range(l,3)}
def pats(n,t):
    out=set()
    for sep in it.combinations(range(1,t),n-1):
        a=(0,)+sep+(t,); ls=[y-x for x,y in zip(a,a[1:])]
        if max(ls)<=6: out.add(tuple((7-x)//2 if x%2 else x//2 for x in ls))
    return out
bad={n:set().union(*(pats(n,t) for t in (3,5))) for n in range(3,8)}
tight={n:pats(n,7)-bad[n] for n in bad}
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
        self.anchors=sorted({min(tuple(sorted((f[ei(a,b)],f[ei(b,c)],f[ei(c,d)]))) for f in fs)
                             for b,c in E for a in g[b] for d in g[c] if len({a,b,c,d})==4})
        lim=1<<len(g); self.vs=[[v for v in range(len(g)) if z>>v&1] for z in range(lim)]
        nb=[sum(1<<w for w in g[v]) for v in range(len(g))]
        self.border={}
        for done in range(lim-1):
            for u in self.vs[lim-1-done]:
                todo=1<<u; seen=0; b=0
                while todo:
                    z=todo&-todo; todo-=z; v=z.bit_length()-1
                    seen|=z; b|=nb[v]; todo|=nb[v]&done&~seen
                self.border[done,u]=b&~done&~(1<<u)
    def bounds(self,U):
        n=self.n; lo=np.array([3 if i in U else 1 for i in range(len(self.E))])
        hi=np.full(len(lo),3); u=2*np.array([u for u,v in self.E]); v=2*np.array([v for u,v in self.E])
        while True:
            d=np.full((2*n,2*n),999,dtype=np.int16); np.fill_diagonal(d,0)
            for s in (0,1):
                for b,L in enumerate((2*hi,7-2*lo)):
                    a=u+s; c=v+(s^b); d[a,c]=d[c,a]=L
            for k in range(2*n): d=np.minimum(d,d[:,k,None]+d[k,None,:])
            if min(d[::2,1::2].diagonal())<7: return None
            l=np.maximum(lo,(7-d[u,v+1])//2); h=np.minimum(hi,d[u,v]//2)
            if np.any(l>h): return None
            if np.array_equal(l,lo) and np.array_equal(h,hi):
                return [tuple(range(a,b+1)) for a,b in zip(lo,hi)],np.maximum(0,2-d[::2,1::2]//2),np.minimum(2,d[::2,::2]//2)
            lo,hi=l,h
    def plan(self,l,h):
        lim=1<<self.n; w=[0.0]*lim; choice=[0]*lim; est={}
        for done in range(lim-2,-1,-1):
            bval=float("inf")
            for u in self.vs[lim-1-done]:
                b=self.border[done,u]|1<<u
                if b not in est:
                    vs=self.vs[b]; x=10**len(vs)/120
                    for a,c in it.combinations(vs,2): x*=ratio[int(l[a,c]),int(h[a,c])]
                    est[b]=max(1,x)
                val=est[b]+w[done|1<<u]
                if val<bval: bval=val; choice[done]=u
            w[done]=bval
        order=[]; B={}; ch={u:[] for u in range(self.n)}; done=0
        while done<lim-1:
            u=choice[done]; order.append(u); B[u]=self.vs[self.border[done,u]]; done|=1<<u
        for u in order:
            if B[u]: ch[min(B[u],key=order.index)].append(u)
        return order,B,ch
    def run(self,U,budget):
        b=self.bounds(U)
        if b is None: return False,0,None
        dom,l,h=b; order,B,ch=self.plan(l,h)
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
            arcs=0; states={}
            for u in order:
                left=set([u]+B[u]); seq=[]; a=np.empty((1,0),dtype=np.uint8); eq=np.array([15],dtype=np.uint8)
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
            s.conf_budget(budget); res=s.solve_limited()
            witness=None
            if res is True:
                pos=set(s.get_model())
                witness=tuple(next(x for x in ds if var(i,x) in pos) for i,ds in enumerate(dom))
                assert all(tuple(witness[i] for i in c) not in bad[len(c)] for c in self.C)
            return res,arcs,witness

counts=Counter(); finished=[]; incomplete=[]; failure=None
for n in (12,11,10,9):
    for j,g in enumerate(layers[n]):
        if time.monotonic()-start>232: break
        k=Core(g); pending=[]; tot=0
        # Small cores: try a single circuit first. On a conflict limit,
        # split into the provably sufficient three-unit-path orbits.
        if n<=10:
            res,arcs,w=k.run((),3000); tot+=arcs
            if res is False: finished.append((n,j)); counts["unanchored_UNSAT"]+=1; continue
            if res is True: failure=(n,j,k.E,w); break
        for idx,U in enumerate(k.anchors):
            if time.monotonic()-start>235:
                pending.extend(range(idx,len(k.anchors))); break
            r,arcs,w=k.run(U,7000); tot+=arcs
            if r is False: counts["anchored_UNSAT"]+=1
            elif r is None: pending.append(idx); counts["limited"]+=1
            else:
                failure=(n,j,k.E,w); break
        if failure: break
        if pending: incomplete.append((n,j,pending))
        else: finished.append((n,j))
        print("minor",n,j,"3-path orbits",len(k.anchors),"unresolved",pending,
              "arcs",tot,"elapsed",round(time.monotonic()-start,1),flush=True)
    if failure or time.monotonic()-start>232: break
print("complete residual core IDs",finished,"partial",incomplete,"counts",dict(counts),
      "residual unscaled failure (NOT an original counterexample)",failure,
      "elapsed",round(time.monotonic()-start,1),flush=True)
```
