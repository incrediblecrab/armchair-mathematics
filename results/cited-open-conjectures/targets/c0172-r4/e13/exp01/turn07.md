```python
import itertools as I, collections as C, time
from functools import lru_cache
import networkx as nx
from pysat.solvers import Minisat22

# Count unrestricted full maps, not normalized-center extensions, on the
# 65-vertex join whose two standalone masks are disjoint.
spec=[
    (b'O|eKKA@oI@id[@F@?{cE@',14,(5,11,8,7,15),{6}),
    (b'P|eKKA@oI@id[@F@?o_FH_oC',8,(0,9,10,11,15),{7,9,10})
]
def canonical(p):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in p)
P=sorted({canonical(p) for p in I.product(range(4),repeat=5)})
def X(v,c): return 4*v+c+1
def mask(colors): return sum(1<<c for c in set(colors))
class Side:
    def __init__(self,s):
        code,h,path,U=s
        G=nx.from_graph6_bytes(code)
        pl,e=nx.check_planarity(G)
        seen=set()
        sphere=[e.traverse_face(a,b,seen) for a,b in e.edges() if (a,b) not in seen]
        assert pl and all(len(f)==3 for f in sphere)
        rim=tuple(e.neighbors_cw_order(h))
        assert any(path==(r*2)[i:i+5] for r in (rim,rim[::-1]) for i in range(len(r)))
        G.remove_node(h)
        assert G.subgraph(path).number_of_edges()==4 and min(dict(G.degree()).values())>=3
        self.faces=sorted(tuple(sorted(f)) for f in sphere if h not in f and not (set(f)&U))
        assert set(G)-set(I.chain.from_iterable(self.faces))==U
        self.path=path
        self.G=G
        self.inc={v:sum(1<<i for i,f in enumerate(self.faces) if v in f) for v in G}
        self.cnf=[]
        for v in G:
            xs=[X(v,c) for c in range(4)]
            self.cnf.append(xs)
            self.cnf.extend([-a,-b] for a,b in I.combinations(xs,2))
        edges=set(e for f in self.faces for e in I.combinations(f,2))
        for a,b in edges:
            self.cnf.extend([-X(a,c),-X(b,c)] for c in range(4))
        for v in U-set(path):
            self.cnf.extend([X(w,c) for w in G[v] for c in pair] for pair in I.combinations(range(4),2))
    def records(self,p):
        out=C.defaultdict(C.Counter)
        with Minisat22(bootstrap_with=self.cnf+[[X(v,c)] for v,c in zip(self.path,p)]) as s:
            while s.solve():
                m=s.get_model()
                col={v:next(c for c in range(4) if m[X(v,c)-1]>0) for v in self.G}
                s.add_clause([-X(v,c) for v,c in col.items()])
                old={v:mask(col[w] for w in self.G[v]) for v in self.G}
                off=[]
                for v in self.G:
                    if v in self.path or old[v].bit_count()>=3: continue
                    assert old[v].bit_count()==2 and self.inc[v]
                    off.append((self.inc[v],old[v]))
                out[tuple(old[v] for v in self.path)][tuple(sorted(off))]+=1
        return out

# Each bad-vertex event restricts every incident center to one two-color
# palette. Track, as four bitsets, which centers forbid each color.
zero=(0,0,0,0)
def restrict(sig,centers,pair):
    return tuple(z if pair>>c&1 else z|centers for c,z in enumerate(sig))
def supersig(a,b):
    return tuple(x|y for x,y in zip(a,b))
@lru_cache(None)
def terms(off):
    if not off: return ((zero,1),)
    prev=terms(off[:-1])
    d=C.Counter(dict(prev))
    centers,pair=off[-1]
    for sig,z in prev:
        t=restrict(sig,centers,pair)
        if not (t[0]&t[1]&t[2]&t[3]): d[t]-=z
    return tuple((sig,z) for sig,z in d.items() if z)
def center_count(n,sig):
    a,b,c,d=sig
    if a&b&c&d: return 0
    active=a|b|c|d
    triple=(a&b&(c|d))|(c&d&(a|b))
    return 1<<(2*n-active.bit_count()-triple.bit_count())
@lru_cache(None)
def off_count(n,off,seam_sig):
    return sum(coef*center_count(n,supersig(sig,seam_sig)) for sig,coef in terms(off))
def solve_p(sides,p):
    A,B=sides
    ra=A.records(p)
    if not ra: return 0,0,0
    rb=B.records(p)
    if not rb: return 0,0,0
    @lru_cache(None)
    def half(side,old,sig):
        rec=(ra,rb)[side][old]
        return sum(mult*off_count(len(sides[side].faces),off,sig) for off,mult in rec.items())
    total=0
    corepairs=0
    for a,da in ra.items():
        for b,db in rb.items():
            joint=tuple(x|y for x,y in zip(a,b))
            assert all(x.bit_count()>=2 for x in joint)
            deficient=[j for j,z in enumerate(joint) if z.bit_count()==2]
            # Inclusion-exclusion on failed seam tests after old sets are united.
            z=0
            sts=[(zero,zero,1)]
            for j in deficient:
                sts += [(restrict(sa,A.inc[A.path[j]],joint[j]),restrict(sb,B.inc[B.path[j]],joint[j]),-k)
                        for sa,sb,k in sts]
            for sa,sb,k in sts:
                z+=k*half(0,a,sa)*half(1,b,sb)
            assert z>=0
            total+=z
            corepairs+=sum(da.values())*sum(db.values())
    return total,corepairs,len(ra)*len(rb)

# Independently check the counting primitive on explicit small center systems,
# including palette conflicts, multiple bad vertices and pinned seam events.
import random
rng=random.Random(31014)
for _ in range(75):
    n=rng.randrange(1,6)
    ev=lambda:(rng.randrange(1,1<<n),rng.choice((3,5,6,9,10,12)))
    off=tuple(ev() for _ in range(rng.randrange(5)))
    seam=tuple(ev() for _ in range(rng.randrange(4)))
    sg=zero
    for es,pair in seam: sg=restrict(sg,es,pair)
    brute=0
    for cs in I.product(range(4),repeat=n):
        def event(e):
            es,pair=e
            return all(pair>>c&1 for i,c in enumerate(cs) if es>>i&1)
        brute+=all(map(event,seam)) and not any(map(event,off))
    assert brute==off_count(n,off,sg)

parts=[Side(s) for s in spec]
start=time.monotonic()
ans=[]
for p in P:
    count,cp,op=solve_p(parts,p)
    ans.append(count)
    if count:
        print("tuple","".join(map(str,p)),"full maps with this fixed tuple",count,
              "off-seam-extendable core pairs",cp,"old-set pairs",op,flush=True)
observed=sum(1<<i for i,n in enumerate(ans) if n)
assert observed==0x23001500000
orbits=(1,4,12,24,24)
print("exact full labeled maps on the join",sum(c*orbits[len(set(p))] for p,c in zip(P,ans)),
      "passing tuples",sum(orbits[len(set(p))] for p,c in zip(P,ans) if c),
      "fixed-tuple support",hex(observed),"seconds",round(time.monotonic()-start,2))
```
