```python
import itertools as I, collections as C, time
import numpy as np
import networkx as nx
from pysat.solvers import Glucose4

start=time.monotonic()
L=b"QhfBKWFAWD`B?bA@b?GCFK_Nw??"
H=b"Q|eKKE@_M?gBTD[?b_OKC?kcB_G"
def canon(t):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in t)
P=sorted({canon(t) for t in I.product(range(4),repeat=5)})
assert len(P)==51
rev=[P.index(canon(p[::-1])) for p in P]
def reverse(m):
    return sum(1<<j for i,j in enumerate(rev) if m>>i&1)
def words(m):
    return ["".join(map(str,p)) for i,p in enumerate(P) if m>>i&1]
def enc(g):
    g=nx.convert_node_labels_to_integers(g,ordering="sorted")
    return nx.to_graph6_bytes(g,header=False).strip()
def wheel(n):
    k=n-2
    g=nx.cycle_graph(k)
    g.add_edges_from(I.product(range(k),(k,k+1)))
    return enc(g)
def children(code):
    g=nx.from_graph6_bytes(code)
    out=[]
    for a,b in sorted(g.edges()):
        c=nx.contracted_nodes(g,a,b,self_loops=False)
        if c.number_of_edges()!=3*len(c)-6 or min(dict(c.degree()).values())<4: continue
        if nx.node_connectivity(c)<4 or any(nx.is_isomorphic(c,t) for t in out): continue
        out.append(c)
    def score(c):
        return max((sum(c.degree(w)==4 for w in c[v]),c.degree(v)) for v in c)
    return [enc(c) for c in sorted(out,key=lambda c:(score(c),enc(c)),reverse=True)]
def X(v,c):
    return 4*v+c+1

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
        n=len(self.u)
        self.all=(1<<n)-1
        us=np.array(self.u,dtype=np.uint32)
        tests=[(us&(1<<w))!=0 for w in self.v]
        for a,b in self.e:
            ab=(1<<a)|(1<<b)
            tests.append(np.logical_or.reduce([(us&f)==0 for f in fs if (ab&f)==ab]))
        self.cols=[int.from_bytes(np.packbits(t,bitorder="little").tobytes(),"little") for t in tests]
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
    def masks(self,i):
        seam=(self.r*2)[i:i+5]
        cols=[]
        calls=0
        for p in P:
            todo=self.all
            yes=0
            with Glucose4(bootstrap_with=self.cnf+[[X(w,c)] for w,c in zip(seam,p)]) as s:
                while todo:
                    k=(todo&-todo).bit_length()-1
                    cover=self.all
                    calls+=1
                    if s.solve(assumptions=self.req[k]):
                        model=s.get_model()
                        col={w:next(c for c in range(4) if model[X(w,c)-1]>0) for w in self.v}
                        assert tuple(col[w] for w in seam)==p
                        bad=[len({col[z] for z in self.g[w]})<3 for w in self.v]+[col[a]==col[b] for a,b in self.e]
                        for fail,cc in zip(bad,self.cols):
                            if fail: cover &= ~cc
                        yes |= cover
                    else:
                        for sel in s.get_core() or ():
                            assert self.off<=sel<self.off+len(self.cols)
                            cover &= self.cols[sel-self.off]
                    assert (cover>>k)&1
                    todo &= ~cover
            cols.append(yes.to_bytes((len(self.u)+7)//8,"little"))
        mat=np.unpackbits(np.frombuffer(b"".join(cols),dtype=np.uint8).reshape(51,-1),axis=1,bitorder="little")[:,:len(self.u)].T
        ms=mat.astype(np.uint64)@(np.uint64(1)<<np.arange(51,dtype=np.uint64))
        assert np.all(ms)
        return list(map(int,ms)),calls

pool=[L,H]+[wheel(n) for n in (16,17,18)]
for root in (L,H):
    c=children(root)
    for k in sorted({0,len(c)//2}):
        if not c: break
        pool.append(c[k])
        cc=children(c[k])
        if cc: pool.append(cc[0])
pool=list(dict.fromkeys(pool))
freq=C.Counter()
rep={}
by_order=C.Counter()
by_rim=C.Counter()
totcalls=0
for code in pool:
    g=nx.from_graph6_bytes(code)
    hs=sorted((h for h in g if g.degree(h)>=6),key=lambda h:(-g.degree(h),h))
    done=[]
    for h in hs:
        d=Disk(code,h)
        for i in range(len(d.r)):
            ms,nc=d.masks(i)
            totcalls+=nc
            hist=C.Counter(ms)
            first=dict(zip(reversed(ms),reversed(d.u)))
            for m,k in hist.items():
                for val,sgn in ((m,1),(reverse(m),-1)):
                    freq[val]+=k
                    rep.setdefault(val,(code,h,(d.r*2)[i:i+5][::sgn],first[m]))
        done.append(h)
        by_order[len(g)]+=1
        by_rim[len(d.r)]+=1
        if time.monotonic()-start>228: break
    print("parent",code,"tested deletions",done,"of",hs,"elapsed",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>228: break
mins=[]
for m in sorted(freq,key=lambda x:(x.bit_count(),x)):
    if not any((t&m)==t for t in mins): mins.append(m)
common=(1<<51)-1
for m in mins: common &= m
b,a,c=min(((a&c).bit_count(),a,c) for j,a in enumerate(mins) for c in mins[j:])
disjoint=[(a,c) for j,a in enumerate(mins) for c in mins[j:] if not a&c]
print("deletions by order",dict(by_order),"by rim",dict(by_rim),"SAT decisions",totcalls)
print("oriented maximal-marking cases",sum(freq.values()),"unique masks",len(freq),"inclusion-minimal",len(mins),
      "mask-size range",(min(map(int.bit_count,freq)),max(map(int.bit_count,freq))))
print("globally common",words(common),"minimum pair intersection",b,words(a&c))
print("extremizers (graph6, deletion, oriented path, untouched bitset)",rep[a],rep[c],hex(a),hex(c))
print("disjoint minimal-mask pairs",len(disjoint))
for a,c in disjoint[:8]: print("candidate",rep[a],rep[c],hex(a),hex(c))
```
