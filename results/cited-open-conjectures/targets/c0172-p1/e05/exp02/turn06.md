```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import numpy as np
from pysat.solvers import Minisat22
from time import monotonic

F=[tuple(sorted(t)) for t in [
 (0,1,2),(0,1,7),(0,6,7),(0,5,6),(0,4,5),(0,3,4),(0,2,3),
 (2,3,11),(3,4,11),(4,5,12),(5,6,12),(1,7,9),(7,9,13),(8,9,13),
 (1,8,9),(1,2,8),(2,8,10),(2,10,11),(4,11,12),(10,11,12),
 (6,10,12),(6,10,13),(6,7,13),(8,10,13)]]
K=(3,5,9)
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
A=sum(1<<j for j,f in enumerate(F) if set(f).isdisjoint(K))
E=sorted({e for f in F for e in combinations(f,2)})
N=[sum(1<<(u^v^x) for u,v in E if x in (u,v)) for x in range(14)]
I=[sum(1<<j for j,f in enumerate(F) if set(e)<=set(f)) for e in E]
fan=[sum(1<<j for j,s in enumerate(I) if s>>i&1) for i in range(24)]
loss=[sum(1<<i for i,v in enumerate(K) if v in e) for e in E]
def trees():
    nb=N[:]
    for root in range(24):
        allow=sum(1<<j for j,s in enumerate(I) if (s&-s)>=1<<root)
        out=[s&allow for s in fan]
        def dfs(fs,cut,front,dm,k):
            if k>=2: yield fs,cut,nb,dm,k
            if k==12: return
            while front:
                b=front&-front; front-=b; j=b.bit_length()-1
                new=I[j]&~fs
                if not new or dm&loss[j]: continue
                u,v=E[j]; nb[u]^=1<<v; nb[v]^=1<<u
                yield from dfs(fs|new,cut|b,front|out[new.bit_length()-1],dm|loss[j],k+1)
                nb[u]^=1<<v; nb[v]^=1<<u
        yield from dfs(1<<root,0,out[root],0,0)

req=[set() for _ in N]
for j in bits(A):
    for u,v in combinations(F[j],2): req[u].add(v); req[v].add(u)
c=[0,1,2]+[-1]*11
order=[v for v in range(3,14) if v not in K]
def cmap(j):
    if j==len(order):
        if all(len({c[u] for u in bits(N[v])})>=3 for v in K):
            for cols in product(range(4),repeat=3):
                c[3],c[5],c[9]=cols
                yield c[:]
        return
    v=order[j]; blocked={c[u] for u in req[v]}
    for x in range(4):
        if x not in blocked:
            c[v]=x
            yield from cmap(j+1)
    c[v]=-1
maps=np.array(list(cmap(0)),dtype=np.uint8)
assert len(maps)==1792
cols=(np.uint8(1)<<maps.T).copy()
pop=np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
full=(1<<len(maps))-1
@lru_cache(None)
def screen(s):
    if s.bit_count()<=1: return full
    m=np.bitwise_or.reduce(cols[list(bits(s))],axis=0)
    return int.from_bytes(np.packbits(pop[m]>=min(3,s.bit_count()),bitorder="little").tobytes(),"little")

def x(v,i): return 4*v+i+1
class Oracle:
    def __init__(self):
        self.s=Minisat22(); self.starvar={}
        for v in range(14):
            xx=[x(v,i) for i in range(4)]
            self.s.add_clause(xx)
            for a,b in combinations(xx,2): self.s.add_clause([-a,-b])
        for v in range(3):
            for i in range(v+1,4): self.s.add_clause([-x(v,i)])
        for j,f in enumerate(F):
            for u,v in combinations(f,2):
                for i in range(4): self.s.add_clause([-(57+j),-x(u,i),-x(v,i)])
    def act(self,ne):
        if ne not in self.starvar:
            t=81+len(self.starvar); self.starvar[ne]=t
            k=min(3,ne.bit_count())
            if k>=2:
                for bad in combinations(range(4),k-1):
                    self.s.add_clause([-t]+[x(u,i) for u in bits(ne) for i in range(4) if i not in bad])
        return self.starvar[ne]
    def word(self):
        m=self.s.get_model()
        return tuple(next(i for i in range(4) if m[x(v,i)-1]>0) for v in range(14))
def profile(c,nb,ff):
    d=sum(1<<v for v,ne in enumerate(nb) if len({c[u] for u in bits(ne)})<min(3,ne.bit_count()))
    r=sum(1<<i for i,j in enumerate(ff) if len({c[u] for u in F[j]})<3)
    return d,r

start=monotonic(); fail=[]; tested=0; O=Oracle()
for fs,cut,nb,dm,k in trees():
    w=full
    for v in (3,5,9,1,4,7,8,11,12,13,0,2,6,10):
        w &= screen(nb[v])
        if not w: break
    if w: continue
    tested+=1
    if tested%4000==0:
        O.s.delete(); O=Oracle()
    ff=list(bits(A&~fs))
    if not O.s.solve(assumptions=[O.act(s) for s in nb if s.bit_count()>=2]+[57+i for i in ff]):
        fail.append((cut,nb[:],dm,ff))
assert len(fail)==584
print("universal failures independently recovered",len(fail),flush=True)

@lru_cache(None)
def indicators(h):
    tot=1<<h; allm=(1<<tot)-1
    return allm,[allm//((1<<(2*b))-1)*(((1<<b)-1)<<b) for b in (1<<j for j in range(h))]
def cover_hard(cut,nb,dm,ff):
    o=Oracle()
    verts=[o.act(s) for s in nb]; guards=[57+j for j in ff]
    critical=[verts[v] for v in K]
    other=[verts[v] for v in range(14) if v not in K]
    bad=[]
    for t in range(8):
        if any(b&t==b for b in bad): continue
        if not o.s.solve(assumptions=guards+other+[critical[i] for i in bits(t)]):
            bad.append(t)
    h=len(ff); allm,inc=indicators(h)
    hits=[0]*14
    for j,f in enumerate(ff):
        for v in F[f]: hits[v]|=inc[j]
    hard=[verts[v] for v in range(14) if not hits[v] and nb[v].bit_count()>=2]
    witnesses={}
    exposed=0
    while o.s.solve(assumptions=hard):
        c=o.word()
        d,r=profile(c,nb,ff)
        for typ,t in [(0,v) for v in bits(d)]+[(1,i) for i in bits(r)]:
            if not ((r if typ else d)>>t&1): continue
            ass=[p for v,p in enumerate(verts) if not (d>>v&1) and nb[v].bit_count()>=2]
            ass.extend(p for i,p in enumerate(guards) if not (r>>i&1))
            ass.append((guards if typ else verts)[t])
            if o.s.solve(assumptions=ass):
                c=o.word(); nd,nr=profile(c,nb,ff)
                assert not(nd&~d or nr&~r)
                d,r=nd,nr
        exposed+=1
        ok=allm
        for j in bits(r): ok &= ~inc[j]
        for v in bits(d): ok &= hits[v]
        if ok: witnesses[ok]=(c,d,r)
        o.s.add_clause([verts[v] for v in bits(d)]+[guards[j] for j in bits(r)])
    o.s.delete()
    maximal=[p for p in witnesses if not any((p&~q)==0 for q in witnesses if q!=p)]
    bymask=[[p for p in maximal if p>>i&1] for i in range(1<<h)]
    assert all(bymask)
    @lru_cache(None)
    def minimum(left):
        if not left: return ()
        i=min(bits(left),key=lambda j:len(bymask[j]))
        return min(((p,)+minimum(left&~p) for p in bymask[i]),key=len)
    opt=minimum(allm)
    detail=[(''.join(map(str,witnesses[p][0])),tuple(bits(witnesses[p][1])),
             tuple(ff[j] for j in bits(witnesses[p][2])),p.bit_count()) for p in opt]
    return len(opt),tuple(bad),exposed,detail

hist=Counter(); cores=Counter(); hmax=Counter(); best=None; triple=None
for cut,nb,dm,ff in fail:
    n,core,exp,words=cover_hard(cut,nb,dm,ff)
    hist[n,dm.bit_count()]+=1; cores[core]+=1; hmax[exp]+=1
    rank=(n,len(ff),exp)
    case=(n,[E[j] for j in bits(cut)],[tuple(bits(nb[v])) for v in K],
          [(j,F[j]) for j in ff],core,words)
    if best is None or rank>best[0]: best=rank,case
    if 7 in core and (triple is None or rank>triple[0]): triple=rank,case
print("exact minimum cover size,demotions: counts",sorted(hist.items()))
print("minimal bad critical subsets (bits 1:3,2:5,4:9); all noncritical stars and eligible faces required:",sorted(cores.items()))
print("number of maximal satisfiable profiles per cut",sorted(hmax.items()))
print("largest minimum; then eligible face count and profile count:",best)
print("strongest example requiring all three critical stars at once:",triple)
print("elapsed",round(monotonic()-start,1))
```
