```python
import itertools as I, collections as C, time
import numpy as np
import networkx as nx
from pysat.solvers import Glucose4

parents = [
 b"QhfBKWFAWD`B?bA@b?GCFK_Nw??", b"Q|eKKE@_M?gBTD[?b_OKC?kcB_G",
 b"OhCGGC@?G?_@?@_?~~~~}", b"PhCGGC@?G?_@?@??o?N~~~~w",
 b"QhCGGC@?G?_@?@??_?K?@~~~~~o", b"PlpkO]B@[@_b_Bc?__xgB{??",
 b"OlpkO]B`[Go@c@@Be_^_?", b"PlbKo[R@W`_bCBK?__zGB{??",
 b"OlqYWlBCY@aBK@OBk?^_?", b"P|eKKA@oI@id[@F@?o_FH_oC",
 b"O|eKKA@oI@id[@F@?{cE@", b"P|eKKE@_M?gBTD[?b_OLc?wC"]
def canon(t):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in t)
P=sorted({canon(t) for t in I.product(range(4),repeat=5)})
rev=[P.index(canon(p[::-1])) for p in P]
def rm(m):
    return sum(1<<j for i,j in enumerate(rev) if m>>i&1)
def pack(arr):
    return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")
def unpack(m,n):
    return np.unpackbits(np.frombuffer(m.to_bytes((n+7)//8,"little"),dtype=np.uint8),bitorder="little")[:n]
def X(w,c): return 4*w+c+1
perms=[]
for p,j in zip(P,rev):
    m=dict(zip(p[::-1],P[j]))
    m.update(zip(sorted(set(range(4))-set(m)),sorted(set(range(4))-set(m.values()))))
    perms.append(np.array([sum(1<<m[c] for c in range(4) if z>>c&1) for z in range(16)],dtype=np.uint32))
pw=np.uint64(1)<<np.arange(51,dtype=np.uint64)
class Disk:
    def __init__(self,parent,h):
        g=nx.from_graph6_bytes(parent)
        pl,e=nx.check_planarity(g)
        assert pl and nx.node_connectivity(g)>=4
        seen=set()
        sphere=[e.traverse_face(a,b,seen) for a,b in e.edges() if (a,b) not in seen]
        assert all(len(f)==3 for f in sphere)
        r=list(e.neighbors_cw_order(h))
        self.r=min(tuple((s+s)[i:i+len(s)]) for s in (r,r[::-1]) for i in range(len(r)))
        self.faces=sorted(tuple(sorted(f)) for f in sphere if h not in f)
        g.remove_node(h)
        self.g=g
        self.v=sorted(g)
        self.e=sorted(tuple(sorted(edge)) for edge in g.edges())
        assert len(r)>=6 and g.subgraph(r).number_of_edges()==len(r) and min(dict(g.degree()).values())>=3
        fs=[sum(1<<w for w in f) for f in self.faces]
        ts={0}
        for f in fs: ts |= {t|f for t in ts}
        full=sum(1<<w for w in g)
        self.u=sorted((full^t for t in ts),key=lambda u:(u.bit_count(),u))
        self.n=len(self.u)
        self.all=(1<<self.n)-1
        us=np.array(self.u,dtype=np.uint32)
        self.mark=[(us&f)==0 for f in fs]
        tests=[(us&(1<<w))!=0 for w in self.v]
        for a,b in self.e:
            ab=(1<<a)|(1<<b)
            tests.append(np.logical_or.reduce([col for f,col in zip(fs,self.mark) if f&ab==ab]))
        self.cols=[pack(t) for t in tests]
        self.off=4*(max(g)+1)+1
        sels=list(range(self.off,self.off+len(tests)))
        self.req=[tuple(s for s,on in zip(sels,row) if on) for row in np.asarray(tests).T]
        cnf=[]
        for w in self.v:
            xs=[X(w,c) for c in range(4)]
            cnf.append(xs)
            cnf.extend([-a,-b] for a,b in I.combinations(xs,2))
        for s,w in zip(sels,self.v):
            for pair in I.combinations(range(4),2):
                cnf.append([-s]+[X(z,c) for z in g[w] for c in pair])
        for s,(a,b) in zip(sels[len(g):],self.e):
            cnf.extend([-s,-X(a,c),-X(b,c)] for c in range(4))
        self.cnf=cnf
    def search(self,path,j,todo,relax=False,record=None):
        ignore={self.off+self.v.index(w) for w in path} if relax else set()
        yes=0
        with Glucose4(bootstrap_with=self.cnf+[[X(w,c)] for w,c in zip(path,P[j])]) as s:
            while todo:
                k=(todo&-todo).bit_length()-1
                cover=self.all
                req=self.req[k] if not ignore else tuple(q for q in self.req[k] if q not in ignore)
                if s.solve(assumptions=req):
                    model=s.get_model()
                    col={w:next(c for c in range(4) if model[X(w,c)-1]>0) for w in self.v}
                    assert tuple(col[w] for w in path)==P[j]
                    sets={w:sum(1<<z for z in {col[v] for v in self.g[w]}) for w in self.v}
                    bad=[sets[w].bit_count()<3 and self.off+t not in ignore for t,w in enumerate(self.v)]
                    bad.extend(col[a]==col[b] for a,b in self.e)
                    for fail,cc in zip(bad,self.cols):
                        if fail: cover &= ~cc
                    yes |= cover&todo
                    if record is not None:
                        ids=np.flatnonzero(unpack(cover&todo,self.n))
                        actual=np.tile(np.array([sets[w] for w in path],dtype=np.uint32),(len(ids),1))
                        for f,on in zip(self.faces,self.mark):
                            used={col[v] for v in f}
                            if len(used)!=3:
                                assert not on[ids].any()
                                continue
                            missing=15^sum(1<<c for c in used)
                            for w in f:
                                if w in path: actual[:,path.index(w)] |= on[ids].astype(np.uint32)*missing
                        if not relax: assert np.isin(actual,[7,11,13,14,15]).all()
                        record[ids,j]=actual@(np.uint32(1)<<(4*np.arange(5,dtype=np.uint32)))
                else:
                    for q in s.get_core() or ():
                        assert q not in ignore and self.off<=q<self.off+len(self.cols)
                        cover &= self.cols[q-self.off]
                assert cover>>k&1
                todo &= ~cover
        return yes

t0=time.monotonic()
rows={}
freq=C.Counter()
for g in parents:
    G=nx.from_graph6_bytes(g)
    for h in G:
        if G.degree(h)<6: continue
        d=Disk(g,h)
        paths=[]
        for i in range(len(d.r)):
            path=(d.r*2)[i:i+5]
            ms=np.stack([unpack(d.search(path,j,d.all),d.n) for j in range(51)],axis=1).astype(np.uint64)@pw
            counts=C.Counter(map(int,ms))
            freq.update(counts)
            for m,k in counts.items(): freq[rm(m)]+=k
            paths.append((path,ms))
        rows[g,h]=paths
dis=[(a,b) for a,b in I.combinations_with_replacement(sorted(freq),2) if not a&b]
active={m for pair in dis for m in pair}
ncand=sum(freq[a]*freq[b] for a,b in dis)
assert len(rows)==46 and sum(freq.values())==3863612 and all(rm(m) in active for m in active)
print("strict screen: disjoint mask pairs, participating masks, participating cases, disjoint unordered case pairs",
      len(dis),len(active),sum(freq[m] for m in active),ncand,"seconds",round(time.monotonic()-t0,2),flush=True)

# For each (strict mask, off-seam mask), collect actual seam-neighbor sets
# from one verified side witness per realizable tuple per case. If the tuple
# is strict-feasible, deliberately retain a witness passing the whole side.
groups={}
def add_groups(strict,tab):
    relaxed=(tab!=0).astype(np.uint64)@pw
    for a0,b0 in np.unique(np.stack((strict,relaxed),axis=1),axis=0):
        a,b=int(a0),int(b0)
        assert a&b==a
        idx=(strict==a0)&(relaxed==b0)
        selected=tab[idx]
        if (a,b) not in groups: groups[a,b]=[0,np.zeros((51,5),dtype=np.uint32)]
        rec=groups[a,b]
        rec[0]+=int(idx.sum())
        for pos in range(5):
            vals=(selected>>(4*pos))&15
            rec[1][:,pos] |= np.bitwise_or.reduce(np.where(vals!=0,np.uint32(1)<<vals,0),axis=0)
for (g,h),paths in rows.items():
    if not any(set(map(int,np.unique(ms)))&active for _,ms in paths): continue
    d=Disk(g,h)
    for path,ms in paths:
        keep=np.isin(ms,list(active))
        if not keep.any(): continue
        tab=np.zeros((d.n,51),dtype=np.uint32)
        for j in range(51):
            knows=(ms&pw[j])!=0
            strict=pack(keep&knows)
            if strict: assert d.search(path,j,strict,record=tab)==strict
            todo=pack(keep&~knows)
            if todo: d.search(path,j,todo,relax=True,record=tab)
        tab=tab[keep]
        fwd=ms[keep]
        add_groups(fwd,tab)
        back=np.zeros_like(tab)
        for j,z in enumerate(rev):
            for pos in range(5):
                back[:,z] |= perms[j][(tab[:,j]>>(4*pos))&15]<<(4*(4-pos))
        add_groups(np.array([rm(int(x)) for x in fwd],dtype=np.uint64),back)
assert sum(k for k,pr in groups.values())==sum(freq[m] for m in active)
by=C.defaultdict(list)
for (a,b),(n,profiles) in groups.items(): by[a].append((b,n,profiles))
# Union size lookup over all EXACT neighbor sets observed at an individual
# vertex. Correlations between positions are unneeded for a universal pass.
from functools import lru_cache
@lru_cache(None)
def ok(x,y):
    return all((a|b).bit_count()>=3 for a in range(1,16) if x>>a&1
               for b in range(1,16) if y>>b&1)
@lru_cache(None)
def inds(m): return [j for j in range(51) if m>>j&1]
passed=both_relaxed=0
failed=[]
minimum=51
group_pairs=0
for a,c in dis:
    for b,n,first in by[a]:
        for e,q,second in by[c]:
            group_pairs+=1
            shared=b&e
            certified=0
            for j in inds(shared):
                if all(ok(int(x),int(y)) for x,y in zip(first[j],second[j])):
                    certified |= 1<<j
            if certified:
                passed+=n*q
                if not ((a&e)|(b&c)): both_relaxed+=n*q
                minimum=min(minimum,certified.bit_count())
            else: failed.append((a,b,c,e,n*q,shared.bit_count()))
print("distinct (strict,off-seam) classes",len(groups),"disjoint-strict class pairs",group_pairs,
      "exact five-union certificates",passed,"neither side selectable strict",both_relaxed,
      "fewest certified patterns among passing classes",minimum,"unresolved",sum(x[4] for x in failed))
print("first unresolved classes",[(hex(a),hex(b),hex(c),hex(e),n,k) for a,b,c,e,n,k in failed[:6]],
      "total seconds",round(time.monotonic()-t0,2))
assert passed+sum(x[4] for x in failed)==ncand
```
