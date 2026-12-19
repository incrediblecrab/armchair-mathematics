```python
import collections as C, itertools as I, time
import numpy as np
import networkx as nx
from pysat.solvers import Glucose4

# Extend the same seam test to double wheels with BOTH hubs split.
# The cuts on each side are either two rim steps apart or as far apart
# as possible. Exhaust their relative placements, up to dihedral symmetry.
def split_parent(k,A,B):
    g=nx.cycle_graph(k)
    for (a,b),v in zip((A,B),(k,k+2)):
        a,b=sorted((a,b))
        g.add_edge(v,v+1)
        g.add_edges_from((v,x) for x in range(a,b+1))
        g.add_edges_from((v+1,x) for x in list(range(b,k))+list(range(a+1)))
    return nx.to_graph6_bytes(g,header=False).strip()
def placements(k):
    def canonical(A,B):
        out=[]
        for sign,t in I.product((-1,1),range(k)):
            f=lambda p:tuple(sorted((sign*x+t)%k for x in p))
            out.append(tuple(sorted((f(A),f(B)))))
        return min(out)
    return sorted({canonical((0,a),(t,(t+b)%k))
                   for a,b in I.combinations_with_replacement((2,k//2),2)
                   for t in range(k)})
def canon(t):
    m={}
    return tuple(m.setdefault(c,len(m)) for c in t)
P=sorted({canon(t) for t in I.product(range(4),repeat=5)})
rev=[P.index(canon(p[::-1])) for p in P]
full=(1<<51)-1
from functools import lru_cache
@lru_cache(None)
def reverse(m):
    return sum(1<<j for i,j in enumerate(rev) if m>>i&1)
def X(v,c): return 4*v+c+1
def pack(a): return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def transpose(cols,n):
    raw=b"".join(x.to_bytes((n+7)//8,"little") for x in cols)
    bits=np.unpackbits(np.frombuffer(raw,np.uint8).reshape(51,-1),bitorder="little",axis=1)[:,:n]
    return (np.uint64(1)<<np.arange(51,dtype=np.uint64))@bits.astype(np.uint64)
class Side:
    def __init__(self,g,e,h):
        seen=set()
        sphere=[e.traverse_face(a,b,seen) for a,b in e.edges() if (a,b) not in seen]
        assert all(len(f)==3 for f in sphere)
        r=list(e.neighbors_cw_order(h))
        self.r=min(tuple((s+s)[i:i+len(s)]) for s in (r,r[::-1]) for i in range(len(r)))
        self.faces=sorted(tuple(sorted(f)) for f in sphere if h not in f)
        g=g.copy()
        g.remove_node(h)
        self.g=g
        self.v=sorted(g)
        self.edges=sorted(tuple(sorted(ab)) for ab in g.edges())
        assert len(r)>=6 and g.subgraph(r).number_of_edges()==len(r) and min(dict(g.degree()).values())>=3
        fs=[sum(1<<w for w in f) for f in self.faces]
        ts={0}
        for f in fs: ts|={t|f for t in ts}
        base=sum(1<<w for w in g)
        self.u=sorted((base^t for t in ts),key=lambda u:(u.bit_count(),u))
        self.n=len(self.u)
        self.all=(1<<self.n)-1
        us=np.array(self.u,dtype=np.uint32)
        marks=[(us&f)==0 for f in fs]
        tests=[(us&(1<<w))!=0 for w in self.v]
        for a,b in self.edges:
            ab=(1<<a)|(1<<b)
            tests.append(np.logical_or.reduce([col for f,col in zip(fs,marks) if f&ab==ab]))
        self.cols=[pack(t) for t in tests]
        self.off=4*(max(g)+1)+1
        sels=list(range(self.off,self.off+len(tests)))
        self.req=[tuple(s for s,on in zip(sels,row) if on) for row in np.asarray(tests).T]
        clauses=[]
        for v in g:
            xs=[X(v,c) for c in range(4)]
            clauses.append(xs)
            clauses.extend([-a,-b] for a,b in I.combinations(xs,2))
        for s,w in zip(sels,self.v):
            for pair in I.combinations(range(4),2):
                clauses.append([-s]+[X(z,c) for z in g[w] for c in pair])
        for s,(a,b) in zip(sels[len(g):],self.edges):
            clauses.extend([-s,-X(a,c),-X(b,c)] for c in range(4))
        self.cnf=clauses
    def search(self,path):
        skip={self.v.index(w) for w in path}
        ss=[]
        rr=[]
        for p in P:
            with Glucose4(bootstrap_with=self.cnf+[[X(w,c)] for w,c in zip(path,p)]) as s:
                yes=0
                for mode in (0,1):
                    todo=self.all^yes
                    while todo:
                        k=(todo&-todo).bit_length()-1
                        fixed=self.req[k]
                        if mode: fixed=[q for q in fixed if q-self.off not in skip]
                        cover=self.all
                        if s.solve(assumptions=fixed):
                            model=s.get_model()
                            col={w:next(c for c in range(4) if model[X(w,c)-1]>0) for w in self.v}
                            for i,w in enumerate(self.v):
                                if (not mode or i not in skip) and len({col[v] for v in self.g[w]})<3:
                                    cover &= ~self.cols[i]
                            for i,(a,b) in enumerate(self.edges,len(self.v)):
                                if col[a]==col[b]: cover &= ~self.cols[i]
                            yes|=cover
                        else:
                            for q in s.get_core() or ():
                                assert self.off<=q<self.off+len(self.cols) and (not mode or q-self.off not in skip)
                                cover &= self.cols[q-self.off]
                        assert cover>>k&1
                        todo &= ~cover
                    (rr if mode else ss).append(yes)
        return transpose(ss,self.n),transpose(rr,self.n)

baseline=[
 b"QhfBKWFAWD`B?bA@b?GCFK_Nw??", b"Q|eKKE@_M?gBTD[?b_OKC?kcB_G",
 b"OhCGGC@?G?_@?@_?~~~~}", b"PhCGGC@?G?_@?@??o?N~~~~w",
 b"QhCGGC@?G?_@?@??_?K?@~~~~~o", b"PlpkO]B@[@_b_Bc?__xgB{??",
 b"OlpkO]B`[Go@c@@Be_^_?", b"PlbKo[R@W`_bCBK?__zGB{??",
 b"OlqYWlBCY@aBK@OBk?^_?", b"P|eKKA@oI@id[@F@?o_FH_oC",
 b"O|eKKA@oI@id[@F@?{cE@", b"P|eKKE@_M?gBTD[?b_OLc?wC"]
new={k:[split_parent(k,A,B) for A,B in placements(k)] for k in (12,13,14)}
print("split placement orbits per k", {k:len(x) for k,x in new.items()},flush=True)
seq=baseline+[g for row in I.zip_longest(*new.values()) for g in row if g]
freq=C.Counter()
rep={}
orders=C.Counter()
nparents=0
t=time.monotonic()
for idx,code in enumerate(seq):
    g=nx.from_graph6_bytes(code)
    pl,em=nx.check_planarity(g)
    assert pl and nx.node_connectivity(g)>=4
    for h in g:
        if g.degree(h)<6: continue
        d=Side(g,em,h)
        for i in range(len(d.r)):
            path=(d.r*2)[i:i+5]
            a,b=d.search(path)
            assert np.all(a) and np.all((a&b)==a)
            keys,first,count=np.unique(np.stack((a,b),axis=1),axis=0,return_index=True,return_counts=True)
            for (s,r),j,n in zip(keys,first,count):
                s,r=int(s),int(r)
                for key,pa in (((s,r),path),((reverse(s),reverse(r)),path[::-1])):
                    freq[key]+=int(n)
                    rep.setdefault(key,(code,h,pa,d.u[j]))
        orders[len(g)]+=1
    nparents+=1
    if nparents%10==0: print("parents",nparents,"elapsed",round(time.monotonic()-t,1),flush=True)
    if time.monotonic()-t>215: break
by=C.defaultdict(list)
for (s,r),n in freq.items(): by[s].append((r,n))
dis=ones=twos=weakdis=0
weakpairs=[]
nstrict=0
for a,c in I.combinations_with_replacement(sorted(by),2):
    if a&c: continue
    nstrict+=1
    for b,n in by[a]:
        for e,q in by[c]:
            dis+=n*q
            if (a&e)|(b&c): ones+=n*q
            else:
                twos+=n*q
                if not b&e: weakdis+=n*q
                weakpairs.append((not bool(b&e),(b&e).bit_count(),n*q,rep[a,b],rep[c,e]))
weakpairs.sort(key=lambda t:(not t[0],t[1],-t[2]))
print("parents",nparents,"of",len(seq),"deletions by order",dict(orders),"oriented maximal-marking cases",sum(freq.values()))
print("strict masks",len(by),"strict/relaxed classes",len(freq),"disjoint strict mask pairs",nstrict,
      "unordered disjoint cases",dis,"one-side-strict certificates",ones,
      "requiring two relaxed sides",twos,"disjoint relaxed cases",weakdis)
print("reciprocal candidate classes",len(weakpairs),"first",weakpairs[:6])
```

