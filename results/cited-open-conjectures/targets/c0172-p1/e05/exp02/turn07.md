```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Minisat22

F=[tuple(sorted(t)) for t in [
 (0,1,2),(0,1,7),(0,6,7),(0,5,6),(0,4,5),(0,3,4),(0,2,3),
 (2,3,11),(3,4,11),(4,5,12),(5,6,12),(1,7,9),(7,9,13),(8,9,13),
 (1,8,9),(1,2,8),(2,8,10),(2,10,11),(4,11,12),(10,11,12),
 (6,10,12),(6,10,13),(6,7,13),(8,10,13)]]
P=[list(range(14)),[1,0,2]+list(range(14,25)),[0,18,1]+list(range(25,36))]
BF=[]; owners=[]; loc=[]
for i,p in enumerate(P):
    for j,f in enumerate(F):
        if j==0 or (i,j)==(1,1): continue
        BF.append(tuple(sorted(p[v] for v in f))); owners.append(i); loc.append(j)
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def vm(t): return sum(1<<v for v in t)
class Graph:
    def __init__(self,n,ff,K):
        self.n=n; self.ff=ff; self.K=tuple(sorted(K)); self.all=(1<<n)-1
        self.E=sorted({e for f in ff for e in combinations(f,2)})
        self.N=[vm(u^v^x for u,v in self.E if x in (u,v)) for x in range(n)]
        self.I=[vm(i for i,f in enumerate(ff) if set(e)<=set(f)) for e in self.E]
        self.A=vm(i for i,f in enumerate(ff) if set(self.K).isdisjoint(f))
        self.fm=list(map(vm,ff))
        self.loss=[vm(v for v in e if v in self.K) for e in self.E]
        assert all(s.bit_count()==2 for s in self.I)
    def deleted(self,cut):
        nb=self.N[:]
        for j in bits(cut):
            u,v=self.E[j]; nb[u]^=1<<v; nb[v]^=1<<u
        return nb
    def trees(self):
        fan=[vm(j for j,s in enumerate(self.I) if s>>i&1) for i in range(len(self.ff))]
        for root in range(len(fan)):
            allow=vm(j for j,s in enumerate(self.I) if (s&-s)>=1<<root)
            out=[s&allow for s in fan]
            def dfs(fs,cut,front,dm,k):
                if k>=2: yield cut,self.A&~fs,dm
                if k==12: return
                while front:
                    b=front&-front; front-=b; j=b.bit_length()-1
                    new=self.I[j]&~fs
                    if new and not dm&self.loss[j]:
                        yield from dfs(fs|new,cut|b,front|out[new.bit_length()-1],dm|self.loss[j],k+1)
            yield from dfs(1<<root,0,out[root],0,0)
G=Graph(14,F,(3,5,9))
B=Graph(36,BF,{p[v] for p in P for v in G.K})
assert (len(G.E),len(B.E),len(set(BF)),B.A.bit_count())==(36,102,68,32)

class Oracle:
    def __init__(self,g,pair=False):
        self.g=g; self.pair=pair; self.calls=0; self.reset()
    def x(self,b,v,i): return 4*(b*self.g.n+v)+i+1
    def fresh(self):
        self.top+=1
        return self.top
    def reset(self):
        if hasattr(self,"s"): self.s.delete()
        g=self.g; self.s=Minisat22(); self.r=[]; self.st={}
        self.top=4*g.n*(1+self.pair)
        for b in range(1+self.pair):
            for v in range(g.n):
                xs=[self.x(b,v,i) for i in range(4)]
                self.s.add_clause(xs)
                for u,w in combinations(xs,2): self.s.add_clause([-u,-w])
            rr=[]
            for f in g.ff:
                t=self.fresh(); rr.append(t)
                for u,v in combinations(f,2):
                    for i in range(4):
                        self.s.add_clause([-t,-self.x(b,u,i),-self.x(b,v,i)])
            self.r.append(rr)
        for v in range(3):
            for i in range(v+1,4): self.s.add_clause([-self.x(0,v,i)])
        if self.pair:
            diffs=[]
            for v in range(g.n):
                t=self.fresh(); diffs.append(t)
                for i in range(4):
                    self.s.add_clause([t,-self.x(0,v,i),self.x(1,v,i)])
            for t,u in combinations(diffs,2): self.s.add_clause([-t,-u])
    def test(self,nn,active,mark,active1=None,mark1=None,words=False):
        if self.calls and self.calls%8000==0: self.reset()
        self.calls+=1
        ass=[]
        for b,(vv,ff) in enumerate([(active,mark)]+([(active1,mark1)] if self.pair else [])):
            ass.extend(self.r[b][j] for j in bits(ff))
            for v in bits(vv):
                ne=nn[v]; k=min(3,ne.bit_count())
                if k<2: continue
                key=b,ne
                if key not in self.st:
                    t=self.fresh(); self.st[key]=t
                    for bad in combinations(range(4),k-1):
                        self.s.add_clause([-t]+[self.x(b,u,i) for u in bits(ne) for i in range(4) if i not in bad])
                ass.append(self.st[key])
        ok=self.s.solve(assumptions=ass)
        if not words or not ok: return ok
        m=self.s.get_model()
        return [tuple(next(i for i in range(4) if m[self.x(b,v,i)-1]>0)
                      for v in range(self.g.n)) for b in range(1+self.pair)]

req=[set() for _ in G.N]
for j in bits(G.A):
    for u,v in combinations(F[j],2): req[u].add(v); req[v].add(u)
c=[0,1,2]+[-1]*11
order=[v for v in range(3,14) if v not in G.K]
def cmap(j):
    if j==len(order):
        if all(len({c[u] for u in bits(G.N[v])})>=3 for v in G.K):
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
assert len(maps)==1792 and all(len(set(row[list(F[1])]))==3 for row in maps)
cols=(np.uint8(1)<<maps.T).copy()
pop=np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
full=(1<<len(maps))-1
@lru_cache(None)
def screen(s):
    if s.bit_count()<=1: return full
    m=np.bitwise_or.reduce(cols[list(bits(s))],axis=0)
    return int.from_bytes(np.packbits(pop[m]>=min(3,s.bit_count()),bitorder="little").tobytes(),"little")
def easy(nn,act):
    w=full
    for v in bits(act):
        w &= screen(nn[v])
        if not w: return False
    return True

areas=[vm(loc[j] for j in bits(B.A) if owners[j]==i) for i in range(3)]
proj=[{B.E.index(tuple(sorted((p[u],p[v])))):j for j,(u,v) in enumerate(G.E)} for p in P]
pieces=[vm(m) for m in proj]
shared=(0,1,2,18)
occ={u:[(i,p.index(u)) for i,p in enumerate(P) if u in p] for u in shared}
priv=[vm(v for v,u in enumerate(p) if u not in shared) for p in P]
OG=Oracle(G); OB=Oracle(B)
@lru_cache(32768)
def data(i,ec):
    cc=vm(proj[i][j] for j in bits(ec)); elig=areas[i]
    for j in bits(cc): elig &= ~G.I[j]
    return G.deleted(cc),elig
@lru_cache(65536)
def local(i,ec,act):
    nn,elig=data(i,ec)
    return easy(nn,act) or OG.test(nn,act,elig|(3 if i==1 else 1))
def join(cut):
    ecs=[cut&m for m in pieces]; ns=[data(i,e)[0] for i,e in enumerate(ecs)]
    act=priv[:]
    for u in shared:
        i,v=max(occ[u],key=lambda t:(ns[t[0]][t[1]].bit_count(),t[0]!=1))
        if ns[i][v].bit_count()<3: return False
        act[i]|=1<<v
    return all(local(i,ecs[i],act[i]) for i in (1,0,2))

def minimal_critical(g,o,nn,elig):
    kk=vm(g.K); found=set(); visited=set()
    def go(t):
        if t in visited: return
        visited.add(t)
        core=next((m for m in found if m&t==m),None)
        if core is None:
            if o.test(nn,(g.all^kk)|t,elig): return
            core=t
            for v in bits(t):
                smaller=core^(1<<v)
                if not o.test(nn,(g.all^kk)|smaller,elig): core=smaller
            found.add(core)
        for v in bits(core): go(t^(1<<v))
    go(kk)
    return tuple(sorted(found))

def profile(g,nn,c,elig):
    d=vm(v for v,ne in enumerate(nn) if len({c[u] for u in bits(ne)})<min(3,ne.bit_count()))
    r=vm(j for j in bits(elig) if len({c[v] for v in g.ff[j]})<3)
    return d,r

start=monotonic()
for g,o,name,expected in [(G,OG,"G14",298761),(B,OB,"B",919255)]:
    two=Oracle(g,True)
    hard=[]; total=0; totalm=0
    for cut,elig,dm in g.trees():
        total+=1; totalm+=1<<elig.bit_count()
        if g is B and join(cut): continue
        nn=g.deleted(cut)
        if g is G and easy(nn,g.all): continue
        if not o.test(nn,g.all,elig): hard.append((cut,elig,dm,nn))
    assert total==expected
    print(name,"total cuts/masks",total,totalm,"nonuniversal cuts/masks",len(hard),
          sum(1<<e.bit_count() for _,e,_,_ in hard),flush=True)
    hh=Counter(); cores=Counter(); dem=Counter(); role=Counter(); sample=None; first_no_switch=None
    for cut,elig,dm,nn in hard:
        bad=minimal_critical(g,o,nn,elig)
        cores[tuple(sorted(t.bit_count() for t in bad))]+=1
        dem[dm.bit_count()]+=1
        ns=nt=0
        for j in bits(elig):
            f=g.ff[j]; fm=g.fm[j]
            off=o.test(nn,g.all,elig^(1<<j))
            if not off or not o.test(nn,g.all^fm,elig): continue
            ns+=1
            q=two.test(nn,g.all,elig^(1<<j),g.all^fm,elig,words=True)
            if not q: continue
            nt+=1
            c0,c1=q
            d0,r0=profile(g,nn,c0,elig); d1,r1=profile(g,nn,c1,elig)
            delta=[v for v in range(g.n) if c0[v]!=c1[v]]
            assert d0==0 and r0==1<<j and d1 and not d1&~fm and r1==0
            assert len(delta)==1 and delta[0] in f
            role[d1.bit_count()]+=1
            rank=(max(t.bit_count() for t in bad),dm.bit_count(),elig.bit_count(),-cut.bit_count())
            if sample is None or rank>sample[0]:
                mono=[[e for e in g.E if c[e[0]]==c[e[1]]] for c in q]
                sample=(rank,{"deleted":[g.E[h] for h in bits(cut)],"critical neighborhoods":{
                        v:tuple(bits(nn[v])) for v in g.K},"minimal bad":[tuple(bits(t)) for t in bad],
                        "eligible":elig.bit_count(),"switch":f,"changed":delta[0],
                        "off_on":[''.join(map(str,c)) for c in q],"on_deficient":tuple(bits(d1)),
                        "mono_original_including_deleted":mono})
        hh[ns,nt]+=1
        if not nt and first_no_switch is None:
            first_no_switch=([g.E[h] for h in bits(cut)],[g.ff[j] for j in bits(elig)],
                             [tuple(bits(t)) for t in bad],ns)
    print(name,"#switch faces, #one-vertex switch faces: cuts",sorted(hh.items()),
          "demotions",sorted(dem.items()),"minimal critical core sizes",sorted(cores.items()),
          "on-deficiency sizes for one-vertex switches",sorted(role.items()),flush=True)
    print(name,"example",sample,"first without a one-vertex switch",first_no_switch,
          "elapsed",round(monotonic()-start,1),flush=True)
```
