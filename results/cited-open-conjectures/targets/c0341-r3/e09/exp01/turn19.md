```python
import itertools as it
import time
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())

# Verify the best original hull vertex directly on the expanded graph,
# without using the terminal LP for either the upper or the lower bound.
p = tuple(map(int, "332111344344331323434123411142"))
columns = [(158,2),(534,2),(564,1),(785,1),(816,1),(865,2),(1046,2),
           (1082,1),(1512,1),(2280,1),(2889,3),(3207,3),(3304,1),
           (3552,1),(3561,1)]
palette = [b for b,n in columns for _ in range(n)]
assert len(palette) == 23
term = [frozenset(j for j,b in enumerate(palette) if b>>v&1) for v in range(12)]
P = set(range(23))
def extend(a,b,L):
    if L%2:
        z = (a-b) | set(sorted(P-a-b)[:len(a&b)])
        assert len(z)==10 and not z&b
        return extend(a,z,L-1)+[b]
    seq=[a]
    for _ in range(L//2):
        a=seq[-1]
        z=(a-set(sorted(a-b)[:3])) | set(sorted(b-a)[:3])
        seq += [set(sorted(P-a-z)[:10]),z]
    assert seq[-1]==b
    return seq

selected = {((1,2),7),((1,6),1),((1,8),1),((2,6),1),((2,8),1),
            ((4,6),1),((4,10),3),((4,11),1),((7,9),1),((7,11),2),
            ((8,9),2),((9,10),1),((10,11),5)}
tw = [0,1,1,0,1,0,1,1,1,1,1,1]
X = nx.Graph(); X.add_nodes_from(range(12))
col = dict(enumerate(term)); weight=dict(enumerate(tw)); paths=[]
for e,x in zip(E,p):
    u,v=e
    for L in (2*x,9-2*x):
        k=len(X); path=[u]+list(range(k,k+L-1))+[v]
        nx.add_path(X,path); seq=extend(term[u],term[v],L)
        for w,a in zip(path[1:-1],seq[1:-1]):
            col[w]=a; weight[w]=int((e,L) in selected)
        paths.append(path)
assert all(len(col[v])==10 and col[v]<=P for v in X)
assert all(not col[u]&col[v] for u,v in X.edges())
def indep(b):
    ans=sum(tw[v] for v in range(12) if b>>v&1)
    for path in paths:
        a=(b>>path[0])&1; c=(b>>path[-1])&1
        if len(path)==2 and a and c: return -1
        # Exact two-state independent-set DP on the private interiors,
        # conditional on the specified terminal choices.
        off,on=(0,-1000) if not a else (-1000,0)
        for w in path[1:-1]: off,on=max(off,on),off+weight[w]
        ans+=off if c else max(off,on)
    return ans
aa=[indep(b) for b in range(4096)]
Y=nx.Graph()
for u,v in X.edges():
    for t in (0,1): Y.add_edge((u,t),(v,1-t))
og=min(nx.shortest_path_length(Y,(u,0),(u,1)) for u in X)
assert nx.check_planarity(X)[0] and og==9 and sum(weight.values())==23 and max(aa)==10
print("original record: n,m,odd_girth,W,A,first maximizing mask",len(X),X.number_of_edges(),
      og,sum(weight.values()),max(aa),aa.index(max(aa)),"expanded (23:10) coloring verified",flush=True)

# Finish the remaining subtest for pruning an original p by subtracting
# a cut. Instead of pinning a prefix of a residual obstruction, pin the
# whole obstruction. Outside the fair-bit slice there is either an odd
# all-unit cycle, or ONE nonunit chord violated by a simple unit path.
# Enumerate all such simple witnesses, including ones with graph chords.
def numbered(g): return nx.relabel_nodes(g,{v:i for i,v in enumerate(sorted(g))},copy=True)
GG=numbered(G); u0,v0=next(iter(GG.edges()))
g11=nx.Graph(); g11.add_nodes_from(w for w in GG if w!=v0)
for a,b in GG.edges():
    x=u0 if a==v0 else a; y=u0 if b==v0 else b
    if x!=y: g11.add_edge(x,y)
g11=numbered(g11)
M=[m for m in range(32) if m.bit_count()==2]
D=np.array([[2-(a&b).bit_count() for b in range(32)] for a in range(32)],dtype=np.int8)
ratio={(l,h):sum(l<=D[3,m]<=h for m in M)/10 for l in range(3) for h in range(l,3)}
def pats(n,t):
    out=set()
    for sep in it.combinations(range(1,t),n-1):
        a=(0,)+sep+(t,); ls=[y-x for x,y in zip(a,a[1:])]
        if max(ls)<=6: out.add(tuple((7-x)//2 if x%2 else x//2 for x in ls))
    return out
bad={n:pats(n,3)|pats(n,5) for n in range(3,8)}
tight={n:pats(n,7)-bad[n] for n in bad}
def keys(a,js):
    assert len(js)<=8
    cols=np.zeros((len(a),5),dtype=np.uint8)
    for j in js: cols=(cols<<1)|((a[:,j,None]>>np.arange(5,dtype=np.uint8))&1)
    cols.sort(axis=1); out=np.zeros(len(a),dtype=np.int64)
    for c in cols.T: out=(out<<len(js))|c
    return out

class Residual:
    def __init__(self,g,left):
        self.g=g; self.n=len(g)
        self.E=E=sorted(tuple(sorted(e)) for e in g.edges())
        self.ix=ix={e:i for i,e in enumerate(E)}
        def ei(u,v): return ix[tuple(sorted((u,v)))]
        fs=[tuple(ei(f[u],f[v]) for u,v in E) for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
        self.fs=fs
        def orbit(r): return {tuple(sorted((f[i],x) for i,x in r)) for f in fs}
        def induced(q):
            for v in g[q[-1]]:
                if v<=q[0] or v in q or any(v in g[w] for w in q[1:-1]): continue
                r=q+[v]
                if len(r)>=3 and v in g[r[0]]:
                    if r[1]<v: yield tuple(ei(a,b) for a,b in zip(r,r[1:]+r[:1]))
                elif len(r)<7: yield from induced(r)
        self.C=[c for u in g for c in induced([u])]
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
        seen=set(); strong=[]; self.safe=set()
        for r in sorted(raw):
            if r in seen: continue
            o=orbit(r); seen.update(o)
            if len(strong) not in left: self.safe.update(o)
            strong.append(r)
        assert len(strong)==(44 if len(g)==12 else 954)
        def witness(q,ed):
            if len(ed)>=5 and tuple(sorted((i,3) for i in ed[-5:])) in self.safe: return
            if len(ed)>=4 and q[0]<q[-1] and q[-1] in g[q[0]]:
                j=ei(q[-1],q[0]); n=len(ed)
                r=tuple(sorted([(i,3) for i in ed]+[(j,1 if n%2 else 2)]))
                if r not in self.safe: yield r
                if n%2==0 and n>=6:
                    cyc=ed+[j]; ring=cyc+cyc
                    if not any(tuple(sorted((i,3) for i in ring[k:k+5])) in self.safe for k in range(n+1)):
                        yield tuple(sorted((i,3) for i in cyc))
            for v in g[q[-1]]:
                if v not in q: yield from witness(q+[v],ed+[ei(q[-1],v)])
        seen=set(); exact=[]
        for u in g:
            for r in witness([u],[]):
                if r not in seen:
                    o=orbit(r); seen.update(o); exact.append(min(o))
        self.anchors=sorted(exact,key=lambda r:(len(r),r))
        self.uv=tuple(2*np.array(z) for z in zip(*E))
        lim=1<<len(g); self.vs=[[v for v in range(len(g)) if a>>v&1] for a in range(lim)]
        nb=[sum(1<<w for w in g[v]) for v in range(len(g))]
        self.border={}
        for done in range(lim-1):
            for u in self.vs[lim-1-done]:
                todo=1<<u; seen=0; b=0
                while todo:
                    z=todo&-todo; todo-=z; v=z.bit_length()-1
                    seen|=z; b|=nb[v]; todo|=nb[v]&done&~seen
                self.border[done,u]=b&~done&~(1<<u)
    def bounds(self,r):
        forced=dict(r); u,v=self.uv; n=self.n
        lo=np.array([forced.get(i,1) for i in range(len(u))])
        hi=np.array([forced.get(i,3) for i in range(len(u))])
        while True:
            d=np.full((2*n,2*n),999,dtype=np.int16); np.fill_diagonal(d,0)
            for s in (0,1):
                for b,L in enumerate((2*hi,7-2*lo)):
                    a=u+s; c=v+(s^b); d[a,c]=d[c,a]=L
            for k in range(2*n): d=np.minimum(d,d[:,k,None]+d[k,None,:])
            if min(d[::2,1::2].diagonal())<7: return None
            ll=np.maximum(lo,(7-d[u,v+1])//2); hh=np.minimum(hi,d[u,v]//2)
            if np.any(ll>hh): return None
            if np.array_equal(ll,lo) and np.array_equal(hh,hi):
                return [tuple(range(int(a),int(b)+1)) for a,b in zip(lo,hi)],np.maximum(0,2-d[::2,1::2]//2),np.minimum(2,d[::2,::2]//2)
            lo,hi=ll,hh
    def plan(self,l,h):
        lim=1<<self.n; w=[0.0]*lim; choice=[0]*lim; est={}
        for done in range(lim-2,-1,-1):
            best=float("inf")
            for u in self.vs[lim-1-done]:
                b=self.border[done,u]|1<<u
                if b not in est:
                    vs=self.vs[b]; x=10**len(vs)/120
                    for a,c in it.combinations(vs,2): x*=ratio[int(l[a,c]),int(h[a,c])]
                    est[b]=max(1,x)
                val=est[b]+w[done|1<<u]
                if val<best: best=val; choice[done]=u
            w[done]=best
        o=[]; B={}; ch={u:[] for u in range(self.n)}; done=0
        while done<lim-1:
            u=choice[done]; o.append(u); B[u]=self.vs[self.border[done,u]]; done|=1<<u
        for u in o:
            if B[u]: ch[min(B[u],key=o.index)].append(u)
        return o,B,ch
    def solve(self,r,bd,budget,depth):
        dom,l,h=bd; order,B,ch=self.plan(l,h)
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
            states={}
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
                for row in np.unique(np.column_stack(cols)[usable],axis=0).tolist(): add([z for z in row if z])
            fixed={i for i,ds in enumerate(dom) if len(ds)==1}
            def branch(ass,used,depth,lim):
                s.conf_budget(lim); result=s.solve_limited(assumptions=ass)
                if result is True:
                    pos=set(s.get_model())
                    return tuple(next(x for x in ds if var(i,x) in pos) for i,ds in enumerate(dom))
                if result is False or not depth or time.monotonic()-start>244: return result
                avail=[i for i in range(len(dom)) if i not in used]
                if not avail: return None
                i=max(avail,key=lambda j:(sum(bool(set(self.E[j])&set(self.E[k])) for k in used),
                                          -len(dom[j]),-j))
                pending=False
                for x in dom[i]:
                    z=branch(ass+[var(i,x)],used|{i},depth-1,max(2000,lim//2))
                    if isinstance(z,tuple): return z
                    pending|=z is None
                return None if pending else False
            return branch([],fixed,depth,budget)

left12={0,1,2,3,9,11,14,15,16,17,23,25,26,27,32,34,35,36,37,38}
for g,left in ((g11,{895}),(GG,left12)):
    H=Residual(g,left); work=[]; stats=Counter()
    for r in H.anchors:
        b=H.bounds(r)
        if b is None: stats["ineligible"]+=1; continue
        fixed={(i,ds[0]) for i,ds in enumerate(b[0]) if len(ds)==1}
        if any(all(z in fixed for z in a) for a in H.safe):
            stats["closure_contains_completed_anchor"]+=1; continue
        work.append((r,b))
    print("residual",len(g),"actual obstruction orbits after prefix filter",len(H.anchors),
          "screen",dict(stats),"to solve",len(work),flush=True)
    pending=[]; fail=None; completed=set()
    for phase in (0,1):
        todo=work if phase==0 else pending
        pending=[]
        for j,(r,b) in enumerate(todo):
            if time.monotonic()-start>240:
                pending.extend(todo[j:]); break
            fixed={(i,ds[0]) for i,ds in enumerate(b[0]) if len(ds)==1}
            if any(all(z in fixed for z in a) for a in completed):
                stats["subsumed_by_completed_obstruction"]+=1; continue
            z=H.solve(r,b,7000 if not phase else 25000,1 if not phase else 4)
            if z is False:
                stats["Horn_UNSAT"]+=1
                completed.update(tuple(sorted((f[i],x) for i,x in r)) for f in H.fs)
            elif z is None: pending.append((r,b))
            else: fail=(r,z); break
        print("phase",phase,"counts",dict(stats),"remaining",len(pending),"residual witness",fail,
              "elapsed",round(time.monotonic()-start,1),flush=True)
        if fail or not pending or time.monotonic()-start>240: break
    if pending: print("first unresolved exact anchor",pending[0][0],flush=True)
    if fail or time.monotonic()-start>240: break
```
