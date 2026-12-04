```python
import itertools as it
import time
import math
from collections import Counter
from fractions import Fraction
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from scipy.optimize import linprog

# At an eligible vertex, try subtracting a cut even when it makes a
# label ZERO. A zero residual label forces equal endpoint colors; contract
# it. If at most 8 terminals survive, the planar k=2 base case applies.
# Independently construct a (5:2) coloring of every actual quotient used.
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
def ei(a,b): return ix[tuple(sorted((a,b)))]
AUT=[tuple(ei(f[u],f[v]) for u,v in E)
     for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
def induced(s,path):
    for v in G[path[-1]]:
        if v<=s or v in path or any(v in G[w] for w in path[1:-1]): continue
        q=path+[v]
        if len(q)>=3 and v in G[s]:
            if q[1]<v: yield tuple(ei(a,b) for a,b in zip(q,q[1:]+q[:1]))
        else: yield from induced(s,q)
C=sorted(c for s in range(12) for c in induced(s,[s]))
def patterns(n,t,g,allowzero):
    out=set()
    def rec(pre,rem):
        if len(pre)==n-1:
            if not (0 if allowzero else 1)<=rem<g: return
            ls=pre+(rem,)
            out.add(tuple((g-x)//2 if x%2 else x//2 for x in ls))
            return
        for d in range(0 if allowzero else 1,min(g-1,rem)+1): rec(pre+(d,),rem-d)
    rec((),t); return out
bad={n:set().union(*(patterns(n,t,9,False) for t in (3,5,7))) for n in set(map(len,C))}
tight={n:patterns(n,9,9,False)-bad[n] for n in bad}
bad5={n:set().union(*(patterns(n,t,7,True) for t in (1,3,5))) for n in bad}
def eligible(p):
    return min(p)>=1 and max(p)<=4 and all(tuple(p[i] for i in c) not in bad[len(c)] for c in C)
def move(p):
    mid=[i for i,x in enumerate(p) if x in (2,3)]; sig=[0]*30
    for j,c in enumerate(C):
        if tuple(p[i] for i in c) in tight[len(c)]:
            for i in c: sig[i]|=1<<j
    assert all(sig[i] for i in mid)
    for i,j in it.combinations(mid,2):
        if sig[i]!=sig[j]: continue
        for d in (-1,1):
            q=list(p); q[i]+=1; q[j]+=d
            if eligible(q):
                q[i]-=2; q[j]-=2*d
                if eligible(q): return i,j,d
cuts=np.array([[(b>>u^b>>v)&1 for u,v in E] for b in range(2048)],dtype=np.uint8)
ALL=(1<<2048)-1
def bitset(b): return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")
cutedge=[bitset(cuts[:,i]) for i in range(30)]
groups=[]
for c in C:
    words=sum(cuts[:,i].astype(np.int32)<<j for j,i in enumerate(c))
    groups.append([(tuple((z>>j)&1 for j in range(len(c))),bitset(words==z)) for z in np.unique(words)])
cache={}
def viable(p):
    v=ALL
    for i,x in enumerate(p):
        if x==4: v&=cutedge[i]
    for j,c in enumerate(C):
        if not v: break
        w=tuple(p[i] for i in c); key=j,w
        if key not in cache:
            cache[key]=sum(bs for mask,bs in groups[j]
                           if tuple(x-d for x,d in zip(w,mask)) not in bad5[len(c)])
        v&=cache[key]
    return v
def forest(p,b):
    par=list(range(12)); edges=[]
    def find(u):
        while u!=par[u]: u=par[u]
        return u
    for i,(u,v) in enumerate(E):
        if p[i]==1 and ((b>>u^b>>v)&1):
            a,c=find(u),find(v)
            if a!=c: par[a]=c; edges.append(i)
    return edges
def reduction(p):
    raw=viable(p); v=raw
    best=(0,None,())
    while v:
        z=v&-v; v-=z; b=z.bit_length()-1
        fs=forest(p,b)
        if len(fs)>best[0]: best=(len(fs),b,fs)
        if len(fs)>=4: return raw.bit_count(),b,fs
    return raw.bit_count(),None,best[0]
def masks(p,k):
    M=[a for a in range(1<<(2*k+1)) if a.bit_count()==k]
    R={x:[sum(1<<j for j,b in enumerate(M) if x-1<=k-(a&b).bit_count()<=x)
          for a in M] for x in set(p)}
    adj=[[] for _ in range(12)]
    for (u,v),x in zip(E,p): adj[u].append((v,R[x])); adj[v].append((u,R[x]))
    def dfs(dom,left):
        if not left: return tuple(M[b.bit_length()-1] for b in dom)
        u=min(left,key=lambda v:dom[v].bit_count()); cand=dom[u]
        while cand:
            b=cand&-cand; cand-=b; j=b.bit_length()-1; q=dom.copy(); q[u]=b
            for v,rs in adj[u]:
                q[v]&=rs[j]
                if not q[v]: break
            else:
                m=dfs(q,left-{u})
                if m is not None: return m
    dom=[(1<<len(M))-1]*12; dom[0]=1
    return dfs(dom,set(range(12)))
def lift(p,b):
    q=tuple(x-int(d) for x,d in zip(p,cuts[b]))
    assert min(q)>=0 and max(q)<=3 and all(tuple(q[i] for i in c) not in bad5[len(c)] for c in C)
    m=masks(q,2); assert m is not None
    m=tuple(a|(1<<(5+((b>>u)&1))) for u,a in enumerate(m))
    assert all(a.bit_count()==3 and a<128 for a in m)
    assert all(x-1<=3-(m[u]&m[v]).bit_count()<=x for (u,v),x in zip(E,p))
    return m

def var(i,x): return 4*i+x
class Engine:
    def fresh(self): self.n+=1; return self.n
    def conjunction(self,vs):
        key=tuple(sorted(vs))
        if len(key)==1: return key[0]
        if key not in self.ws:
            v=self.fresh(); self.ws[key]=v
            for a in key: self.s.add_clause([-v,a])
        return self.ws[key]
    def __init__(self,seed,nunits):
        self.n=120; self.s=Solver(name="g4"); self.ws={}; self.red={}; self.mc=set()
        forced=dict(seed); add=self.s.add_clause
        self.dom=dom=[(forced[i],) if i in forced else (1,2,3,4) for i in range(30)]
        for i,ds in enumerate(dom):
            vs=[var(i,x) for x in ds]; add(vs)
            for a,b in it.combinations(vs,2): add([-a,-b])
        un=[var(i,4) for i in range(30) if i not in forced]
        enc=CardEnc.equals(un,bound=nunits-sum(x==4 for x in forced.values()),top_id=self.n,encoding=EncType.seqcounter)
        self.n=max(self.n,enc.nv)
        for cl in enc.clauses: add(cl)
        why=[[] for i in E]
        for c in C:
            for ps,t in ((bad[len(c)],False),(tight[len(c)],True)):
                for q in sorted(ps):
                    if any(x not in dom[i] for i,x in zip(c,q)): continue
                    vs=[var(i,x) for i,x in zip(c,q) if len(dom[i])>1]
                    if not t: add([-v for v in vs]); continue
                    mid=[i for i,x in zip(c,q) if x in (2,3)]
                    if mid:
                        z=self.conjunction(vs)
                        for i in mid: why[i].append(z)
        for i,ds in enumerate(dom):
            if any(x in (2,3) for x in ds): add([var(i,x) for x in ds if x in (1,4)]+why[i])
        for a in AUT:
            if {a[i]:x for i,x in seed}!=forced: continue
            pref=[]
            for i,j in enumerate(a):
                if i==j or len(dom[i])==1: continue
                for x,y in it.combinations(dom[i],2): add(pref+[-var(i,y),-var(j,x)])
                z=self.fresh()
                for x in dom[i]: add(pref+[-var(i,x),-var(j,x),z])
                pref=[-z]
    def profile(self):
        pos=set(self.s.get_model())
        return tuple(next(x for x in ds if var(i,x) in pos) for i,ds in enumerate(self.dom))
    def cutmove(self,i,j,d):
        assert (i,j,d) not in self.mc; self.mc.add((i,j,d)); why=set()
        for c in C:
            if i not in c and j not in c: continue
            for b in bad[len(c)]:
                for s in (-1,1):
                    q=tuple(x-s*((k==i)+d*(k==j)) for k,x in zip(c,b))
                    if all(x in self.dom[k] and (k not in (i,j) or x in (2,3)) for k,x in zip(c,q)):
                        why.add(self.conjunction([var(k,x) for k,x in zip(c,q) if len(self.dom[k])>1]))
        self.s.add_clause([var(k,x) for k in (i,j) for x in self.dom[k] if x in (1,4)]+sorted(why))
    def cutreduction(self,b,fs):
        if b not in self.red:
            z=self.fresh(); self.red[b]=z; why=set()
            for i,ds in enumerate(self.dom):
                if 4 in ds and not cuts[b,i]: why.add(var(i,4))
            for c in C:
                d=[int(cuts[b,i]) for i in c]
                for r in bad5[len(c)]:
                    q=tuple(x+y for x,y in zip(r,d))
                    if all(x in self.dom[i] for i,x in zip(c,q)):
                        why.add(self.conjunction([var(i,x) for i,x in zip(c,q) if len(self.dom[i])>1]))
            self.s.add_clause([-z]+sorted(why))
        self.s.add_clause([self.red[b]]+[-var(i,1) for i in fs[:4]])
    def cutmask(self,m):
        ds=[3-(m[u]&m[v]).bit_count() for u,v in E]
        self.s.add_clause([var(i,x) for i,dd in enumerate(ds) for x in self.dom[i] if not x-1<=dd<=x])

def seeds():
    rep=set()
    def paths(q):
        if len(q)==5:
            if q[0] in G[q[-1]] and q[1]<q[-1]: yield q
            return
        for v in G[q[-1]]:
            if v>q[0] and v not in q: yield from paths(q+[v])
    for u in range(12):
        for q in paths([u]):
            c=[ei(a,b) for a,b in zip(q,q[1:]+q[:1])]
            for U in it.combinations(c,3):
                rep.add(min(tuple(sorted((f[i],4 if i in U else 3) for i in c)) for f in AUT))
    return sorted(rep)

start=time.monotonic(); total=Counter(); finished=[]; unscaled=None; redexample=None; leftovers=[]
for j,seed in enumerate(seeds()):
    h=Engine(seed,5); t0=time.monotonic(); st=Counter()
    while time.monotonic()-t0<22 and time.monotonic()-start<210:
        h.s.conf_budget(3000); sat=h.s.solve_limited()
        if sat is None: st["SAT_budget"]+=1; continue
        if not sat: finished.append(j); break
        p=h.profile(); assert eligible(p) and p.count(4)==5
        mv=move(p)
        if mv: h.cutmove(*mv); st["global_pair_cuts"]+=1; continue
        n,b,fs=reduction(p)
        if b is not None:
            m=lift(p,b); h.cutreduction(b,fs); st["contraction_templates"]+=1
            if redexample is None: redexample=(''.join(map(str,p)),b,fs,m)
        else:
            st["no_eligible_cut" if n==0 else "insufficient_contractions"]+=1
            m=masks(p,3)
            if m is None: unscaled=''.join(map(str,p)); break
            if len(leftovers)<3: leftovers.append((''.join(map(str,p)),n,fs,m))
        h.cutmask(m)
    h.s.delete(); total.update(st)
    print("five-unit pentagon seed",j,"exhausted",j in finished,dict(st),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if unscaled or time.monotonic()-start>=210: break
print("complete",finished,"totals",dict(total),"contract-and-lift example",redexample)
print("nonreducing profiles (profile, eligible cuts, best rank, masks)",leftovers)
print("unscaled failure",unscaled,flush=True)
if unscaled:
    p=tuple(map(int,unscaled))
    bits=(np.arange(4096)[None,:]>>np.arange(12)[:,None])&1
    S=1-2*bits
    B=np.array([z for u,v in E for z in (bits[u]^bits[v],1-(bits[u]^bits[v]))])
    L=np.array([z for x in p for z in (2*x,9-2*x)])
    r=linprog(-np.ones(4096),A_eq=S,b_eq=np.ones(12),A_ub=B,b_ub=L,bounds=(0,None),method="highs-ds")
    assert r.success
    def integers(xx):
        a=[Fraction(float(x)).limit_denominator(10**6) for x in xx]
        d=math.lcm(*(x.denominator for x in a))
        return d,np.array([int(x*d) for x in a],dtype=object)
    js=np.flatnonzero(r.x>1e-10); d,v=integers(r.x[js]); e,y=integers(-np.r_[r.eqlin.marginals,r.ineqlin.marginals])
    T=Fraction(int(v.sum()),d)
    assert min(v)>0 and np.all(S[:,js]@v==d) and np.all(B[:,js]@v<=L*d)
    assert min(y[12:])>=0 and min(y@np.vstack((S,B)))>=e and Fraction(int(y[:12].sum()+y[12:]@L),e)==T
    print("exact T",T,"chi_f",2*T/(T-1),"primal",d,list(zip(map(int,js),v)),"dual",e,y.tolist())
```
