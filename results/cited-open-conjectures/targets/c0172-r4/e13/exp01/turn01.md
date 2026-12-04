```python
import tempfile, pathlib, sys
work = pathlib.Path(tempfile.mkdtemp(prefix="four_edge_seam_"))
src = r'''
import itertools, time, collections, pickle
from pathlib import Path
import numpy as np
import networkx as nx
from pysat.solvers import Glucose4

L = b"QhfBKWFAWD`B?bA@b?GCFK_Nw??"
H = b"Q|eKKE@_M?gBTD[?b_OKC?kcB_G"
def canon(t):
    d = {}
    return tuple(d.setdefault(x,len(d)) for x in t)
patterns = sorted({canon(t) for t in itertools.product(range(4), repeat=5)})
assert len(patterns)==51
rev = [patterns.index(canon(p[::-1])) for p in patterns]
def reverse_mask(m):
    return sum(1<<rev[i] for i in range(51) if m>>i&1)
def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def X(v,c):
    return 4*v+c+1

class Disk:
    def __init__(self,g6,h):
        G=nx.from_graph6_bytes(g6)
        planar,em=nx.check_planarity(G)
        assert planar and nx.node_connectivity(G)>=4
        seen=set()
        sphere=[]
        for a,b in em.edges():
            if (a,b) not in seen:
                f=em.traverse_face(a,b,seen)
                assert len(f)==3
                sphere.append(tuple(sorted(f)))
        r=list(em.neighbors_cw_order(h))
        self.rim=min(tuple((s+s)[i:i+len(s)]) for s in (r,r[::-1]) for i in range(len(r)))
        self.faces=sorted(f for f in sphere if h not in f)
        G.remove_node(h)
        self.G=G
        self.V=sorted(G)
        self.E=sorted(tuple(sorted(e)) for e in G.edges())
        assert len(self.rim)>=6 and min(dict(G.degree()).values())>=3
        assert G.subgraph(r).number_of_edges()==len(r)
        self.F=[sum(1<<v for v in f) for f in self.faces]
        touched={0}
        for f in self.F:
            touched.update([x|f for x in touched])
        allv=sum(1<<v for v in G)
        self.U=sorted((allv^t for t in touched),key=lambda u:(u.bit_count(),u))
        self.n=len(self.U)
        self.all=(1<<self.n)-1
        us=np.array(self.U,dtype=np.uint32)
        # One selector per neighborhood, then one per old edge.
        test=[(us & (1<<v))!=0 for v in self.V]
        for a,b in self.E:
            bits=(1<<a)|(1<<b)
            ff=[(us&f)==0 for f in self.F if f&bits==bits]
            test.append(np.logical_or.reduce(ff))
        self.cols=[pack(t) for t in test]
        offset=4*(max(G)+1)+1
        self.sels=list(range(offset,offset+len(test)))
        self.offset=offset
        self.req=[tuple(s for s,flag in zip(self.sels,row) if flag) for row in np.asarray(test).T]
        clauses=[]
        for v in G:
            xs=[X(v,c) for c in range(4)]
            clauses.append(xs)
            clauses.extend([-a,-b] for a,b in itertools.combinations(xs,2))
        for s,v in zip(self.sels,self.V):
            for pair in itertools.combinations(range(4),2):
                clauses.append([-s]+[X(w,c) for w in G[v] for c in pair])
        for s,(a,b) in zip(self.sels[len(self.V):],self.E):
            clauses.extend([[-s,-X(a,c),-X(b,c)] for c in range(4)])
        self.cnf=clauses
    def path(self,i):
        return (self.rim*2)[i:i+5]
    def path_masks(self,i):
        seam=self.path(i)
        yescols=[]
        calls=0
        for p in patterns:
            pins=[[X(v,c)] for v,c in zip(seam,p)]
            yes=0
            todo=self.all
            with Glucose4(bootstrap_with=self.cnf+pins) as s:
                while todo:
                    k=(todo&-todo).bit_length()-1
                    calls+=1
                    if s.solve(assumptions=self.req[k]):
                        model=s.get_model()
                        col={v:next(c for c in range(4) if model[X(v,c)-1]>0) for v in self.V}
                        assert tuple(col[v] for v in seam)==p
                        bad=[len({col[w] for w in self.G[v]})<3 for v in self.V]
                        bad.extend(col[a]==col[b] for a,b in self.E)
                        cover=self.all
                        for fail,cc in zip(bad,self.cols):
                            if fail: cover &= ~cc
                        yes |= cover
                    else:
                        cover=self.all
                        for sel in (s.get_core() or ()):
                            assert self.offset<=sel<self.offset+len(self.cols)
                            cover &= self.cols[sel-self.offset]
                    assert (cover>>k)&1
                    todo &= ~cover
            yescols.append(yes)
        bits=np.array([np.frombuffer(m.to_bytes((self.n+7)//8,"little"),dtype=np.uint8) for m in yescols])
        mat=np.unpackbits(bits,axis=1,bitorder="little")[:,:self.n].T
        masks=mat.astype(np.uint64)@(np.uint64(1)<<np.arange(51,dtype=np.uint64))
        assert np.all(masks!=0)
        return list(map(int,masks)),calls

def summary(rows):
    # rows = (parent,deleted vertex,path index,U-list,mask-list); both orientations.
    freq=collections.Counter()
    example={}
    for tag,h,i,us,ms in rows:
        cnt=collections.Counter(ms)
        for m,num in cnt.items():
            rm=reverse_mask(m)
            freq[m]+=num
            freq[rm]+=num
        for u,m in zip(us,ms):
            if m not in example: example[m]=(tag,h,i,1,u)
            rm=reverse_mask(m)
            if rm not in example: example[rm]=(tag,h,i,-1,u)
    small=[]
    for m in sorted(freq,key=int.bit_count):
        if not any((s&m)==s for s in small): small.append(m)
    best=min(((a&b).bit_count(),a,b) for i,a in enumerate(small) for b in small[i:])
    common=(1<<51)-1
    for m in small: common &= m
    print("oriented cases, unique masks, inclusion-minimal masks:", sum(freq.values()),len(freq),len(small))
    print("standalone mask size range:",min(m.bit_count() for m in freq),max(m.bit_count() for m in freq))
    print("minimum pair intersection:",best[0],"extremizers:",example[best[1]],example[best[2]],
          "hex masks:",hex(best[1]),hex(best[2]))
    print("patterns universal across cases:",["".join(map(str,p)) for i,p in enumerate(patterns) if common>>i&1])
    if not best[0]:
        print("first disjoint minimal-mask pairs:",[(example[a],example[b]) for j,a in enumerate(small) for b in small[j:] if not a&b][:8])
'''
(work/"seam.py").write_text(src)
sys.path.insert(0,str(work))
from seam import *
print("workspace",work,flush=True)
d=Disk(L,4)
print("L-4 rim, faces, maximal markings:",d.rim,len(d.faces),d.n,flush=True)
rows=[]
start=time.monotonic()
for i in range(len(d.rim)):
    t=time.monotonic()
    ms,calls=d.path_masks(i)
    rows.append(("L",4,i,d.U,ms))
    with (work/"L4.pkl").open("wb") as f: pickle.dump(rows,f)
    print("path",d.path(i),"SAT decisions",calls,"unique masks",len(set(ms)),
          "smallest",min(map(int.bit_count,ms)),"seconds",round(time.monotonic()-t,2),flush=True)
    if time.monotonic()-start>210: break
summary(rows)
```
