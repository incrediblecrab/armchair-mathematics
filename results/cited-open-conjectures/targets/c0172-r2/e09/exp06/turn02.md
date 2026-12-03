```python
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
from collections import Counter, defaultdict

work = Path(mkdtemp(prefix="three_block_claws_"))
source = r'''
from itertools import combinations, product
from collections import defaultdict, Counter
from functools import lru_cache
from pysat.solvers import Solver

def tri(*a): return tuple(sorted(a))
def mask(a): return sum(1 << x for x in a)
def bits(a):
    while a:
        b = a & -a
        yield b.bit_length()-1
        a -= b

F14 = [tri(*f) for f in [
 (0,1,2),(0,1,7),(0,2,3),(0,3,4),(0,4,5),(0,5,6),(0,6,7),(1,2,8),
 (1,7,9),(1,8,9),(2,3,11),(2,8,10),(2,10,11),(3,4,11),(4,5,12),
 (4,11,12),(5,6,12),(6,7,13),(6,10,12),(6,10,13),(7,9,13),
 (8,9,13),(8,10,13),(10,11,12)]]
maps=[list(range(14)),[1,0,2]+list(range(14,25)),[0,18,1]+list(range(25,36))]
F=[]
for i,m in enumerate(maps):
    omit={(0,1,2), (0,1,7) if i<2 else (0,2,3)}
    F.extend(tri(*(m[v] for v in f)) for f in F14 if f not in omit)
F=sorted(F+[(0,1,7),(0,1,25)])
D={m[v]:(i,v) for i,m in enumerate(maps) for v in (3,5,9)}
DM=mask(D)
ALL=(1<<36)-1
FM=list(map(mask,F))
E=defaultdict(list)
for j,f in enumerate(F):
    for e in combinations(f,2): E[e].append(j)
assert len(E)==102 and len(F)==68 and all(len(js)==2 for js in E.values())
NB=[0]*36
adj=[[] for f in F]
for (u,v),(j,k) in E.items():
    NB[u]|=1<<v; NB[v]|=1<<u
    adj[j].append((k,(u,v))); adj[k].append((j,(u,v)))
assert all(NB[v].bit_count()==4 for v in D)

def claws():
    # One arm per exit of the central face. Each attachment introduces a
    # fresh primal vertex; pairwise disjoint fresh-vertex sets glue to a disk.
    for root,rf in enumerate(FM):
        if rf & DM: continue
        def arms(cur,used,h):
            for nxt,e in adj[cur]:
                nm=FM[nxt]
                new=nm & ~used
                if new.bit_count()!=1 or DM & mask(e): continue
                hh=h | 1<<nxt
                uu=used | new
                ds=nm&DM
                if not ds:
                    yield from arms(nxt,uu,hh)
                    continue
                assert ds.bit_count()==1
                d=ds.bit_length()-1
                i,t=D[d]
                yield (i,t,-1,uu & ~rf,hh)
                for leaf,cross in adj[nxt]:
                    if d not in cross: continue
                    fresh=FM[leaf] & ~uu
                    if fresh.bit_count()!=1: continue
                    w=next(w for w in cross if w!=d)
                    yield (i,t,maps[i].index(w),(uu|fresh)&~rf,hh|1<<leaf)
        groups=[[] for _ in range(3)]
        for a in arms(root,rf,0):
            exits=[i for i,(j,_) in enumerate(adj[root]) if a[4]>>j&1]
            assert len(exits)==1
            groups[exits[0]].append(a)
        for a in groups[0]:
            for b in groups[1]:
                if a[0]==b[0] or a[3]&b[3]: continue
                for c in groups[2]:
                    if c[0] in (a[0],b[0]) or c[3]&(a[3]|b[3]): continue
                    abc=sorted((a,b,c))
                    yield (1<<root)|a[4]|b[4]|c[4], tuple(x[1] for x in abc),tuple(x[2] for x in abc)

@lru_cache(maxsize=256)
def core(h):
    n=NB.copy()
    lost=[]
    for (v,w),(j,k) in E.items():
        if h>>j&1 and h>>k&1:
            lost.append((v,w))
            n[v]^=1<<w; n[w]^=1<<v
    assert len(lost)==h.bit_count()-1
    return tuple(n)

def verify_disk(h):
    n=core(h)
    bd=defaultdict(set)
    for (u,v),(j,k) in E.items():
        if ((h>>j)^(h>>k))&1: bd[u].add(v); bd[v].add(u)
    assert len(bd)==h.bit_count()+2 and all(len(ns)==2 for ns in bd.values())
    start=next(iter(bd)); seen={start}; todo=[start]
    while todo:
        for w in bd[todo.pop()]:
            if w not in seen: seen.add(w); todo.append(w)
    assert seen==set(bd)
    assert 36 - sum(x.bit_count() for x in n)//2 + (68-h.bit_count()) == 1
    return n

class Engine:
    def __init__(self):
        self.s=Solver(name="g3")
        self.last=144
        self.faces=[]
        self.rich={}
        for v in range(36):
            xx=[4*v+c+1 for c in range(4)]
            self.s.add_clause(xx)
            for x,y in combinations(xx,2): self.s.add_clause([-x,-y])
        for f in F:
            self.last+=1
            self.faces.append(self.last)
            for v,w in combinations(f,2):
                for c in range(4):
                    self.s.add_clause([-self.last,-(4*v+c+1),-(4*w+c+1)])
    def sel(self,ns):
        if ns not in self.rich:
            self.last+=1
            self.rich[ns]=self.last
            t=min(3,ns.bit_count())
            if t:
                for s in combinations(range(4),t-1):
                    self.s.add_clause([-self.last]+[4*w+c+1 for w in bits(ns) for c in range(4) if c not in s])
        return self.rich[ns]
    def prepare(self,h):
        return [self.sel(ns) for ns in core(h)]
    def query(self,h,faces,must):
        n=core(h)
        ass=[self.faces[j] for j in bits(faces)]+[self.sel(n[v]) for v in bits(must)]
        if not self.s.solve(assumptions=ass):
            return None
        mod=set(self.s.get_model())
        co=tuple(next(c for c in range(4) if 4*v+c+1 in mod) for v in range(36))
        assert all(len({co[v] for v in F[j]})==3 for j in bits(faces))
        assert all(len({co[w] for w in bits(n[v])})>=min(3,n[v].bit_count()) for v in bits(must))
        return co
'''
(work/"claw.py").write_text(source)
exec(compile(source,str(work/"claw.py"),"exec"))
print("reusable module",str(work/"claw.py"),flush=True)
rows={}
for h,ts,loss in claws():
    assert h not in rows
    rows[h]=(ts,loss)
print("simple disk claws",len(rows),flush=True)
by=defaultdict(list)
specific=defaultdict(list)
for h,(ts,loss) in rows.items():
    rm=sum(1<<i for i,v in enumerate(loss) if v!=-1)
    by[ts,rm].append(h)
    specific[ts,loss].append(h)
    n=verify_disk(h)
    expected={maps[i][t]:maps[i][w] for i,(t,w) in enumerate(zip(ts,loss)) if w!=-1}
    for d in D:
        assert n[d]==(NB[d]^(1<<expected[d]) if d in expected else NB[d])
print("endpoint triples/reduction masks realized",len(by),"of",27*8)
print("exact loss signatures",len(specific))
for rm in range(8):
    groups=[hs for (ts,r),hs in by.items() if r==rm]
    allh=[h for hs in groups for h in hs]
    if allh:
        print("reduction mask",rm,"disks",len(allh),"target triples",len(groups),
              "size range",(min(h.bit_count() for h in allh),max(h.bit_count() for h in allh)),
              "minima histogram",sorted(Counter(min(h.bit_count() for h in hs) for hs in groups).items()))
mins=set()
for hs in by.values():
    m=min(h.bit_count() for h in hs)
    mins.update(h for h in hs if h.bit_count()==m)
for rm in range(8):
    ls=tuple(8 if rm>>i&1 else -1 for i in range(3))
    hs=specific.get(((9,9,9),ls),[])
    if hs:
        m=min(h.bit_count() for h in hs)
        mins.update(h for h in hs if h.bit_count()==m)
        print("all tips v9, each reduced across 89 only",rm,len(hs),"min faces",m,
              "ties",sum(h.bit_count()==m for h in hs))
    else: print("all tips v9, each reduced across 89 only",rm,0)
print("shortlist",len(mins),flush=True)
engine=Engine()
eligible=mask(j for j,f in enumerate(FM) if not f&DM)
t0=monotonic()
stats=Counter()
first={}
for h in sorted(mins,key=lambda x:(x.bit_count(),x)):
    if monotonic()-t0>200: break
    ts,loss=rows[h]
    k=sum(w!=-1 for w in loss)
    stats[k,"tested"]+=1
    co=engine.query(h,eligible&~h,ALL)
    if co:
        stats[k,"universal_P9"]+=1
        first.setdefault(k,(h,co))
    proper=engine.query(h,((1<<68)-1)^h,ALL)
    if proper: stats[k,"universal_P0"]+=1
print("shortest-claw single-witness counts",sorted(stats.items()))
for k,(h,co) in sorted(first.items()):
    print("sample",k,"hole face indices",list(bits(h)),"tips and lost local labels",rows[h],
          "P9-universal coloring",''.join(map(str,co)))
```
