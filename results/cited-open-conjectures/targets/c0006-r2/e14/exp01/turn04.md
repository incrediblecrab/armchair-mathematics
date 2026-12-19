```python
from itertools import combinations as C, product
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
import hashlib

A6 = ((0,5),(1,5),(1,4),(2,4),(2,3))
def word_table():
    starts = ends = 0
    M = [0]*3
    for t,p in enumerate(p for p in product(range(3),repeat=6)
                         if all(p[i]>=p[j] for i,j in A6)):
        starts |= 1<<(6*t)
        ends |= 1<<(6*t+5)
        for k,r in enumerate(p): M[r] |= 1<<(6*t+k)
    def visit(w,b):
        if len(w)==14:
            yield w
        else:
            for r in range(3):
                z = b | (((b<<1)|starts)&M[r])
                if not z&ends:
                    yield from visit(w+(r,),z)
    return list(visit((),0))

W = word_table()
assert len(W)==158
G = defaultdict(list)
for i,w in enumerate(W):
    G[tuple(w.count(k) for k in range(3))].append(i)
print("Word groups:",[(s,len(g)) for s,g in G.items()],flush=True)

# A local red variable is indexed by the occurrences within its ranks, not
# by the two absolute positions. Only 1->2 and 2->3 can enter a red MC6.
patterns = [
    (6,A6,None),
    (2,((0,1),),0),                   # c with a blue cd in the left half
    (4,((0,3),(1,3),(1,2)),0),       # b with blue be,ce,cd in the left
    (3,((0,2),(0,1)),2),             # e with blue ce,cd in the right
    (5,((0,4),(0,3),(1,3),(1,2)),4) # f with blue bf,be,ce,cd in the right
]
templates = [[(tuple((v[i],v[j]) for i,j in edges),None if k is None else v[k])
              for v in C(range(14),n)] for n,edges,k in patterns]

def minimal(masks):
    out = set()
    for m in sorted(masks,key=lambda v:(v.bit_count(),v)):
        if not any((s&m)==s for s in out): out.add(m)
    return sorted(out)

@lru_cache(None)
def local(idx):
    w = W[idx]
    occ = [w[:i].count(w[i]) for i in range(14)]
    E = {}
    banned = set()
    for i,j in C(range(14),2):
        r,s = w[i],w[j]
        if abs(r-s)==1:
            a,b = (i,j) if r<s else (j,i)
            v = 25*w[a]+5*occ[a]+occ[b]
            if r>s: banned.add(v)
        E[i,j] = (0 if r>=s else -1 if s-r==2 else 1<<v)
    H = defaultdict(set)
    for t,pat in enumerate(templates):
        for edges,anchor in pat:
            if anchor is not None and w[anchor]==1: continue
            mask=0
            for edge in edges: mask |= E[edge]
            if mask<0: continue
            key = None if anchor is None else (t,w[anchor],occ[anchor])
            H[key].add(mask)
    assert 0 not in H[None]
    return banned,{k:minimal(v) for k,v in H.items()}

class Instance:
    def __init__(self,l,r):
        self.p = IDPool()
        self.cnf = []
        self.sizes = (l,r)
        self.sel = []
        for h,size in enumerate((l,r)):
            self.half(h,size)
        self.cut()
    def V(self,*t): return self.p.id(t)
    def half(self,h,size):
        V=self.V
        group=G[size]
        sels={i:V("s",h,i) for i in group}
        self.sel.append(sels)
        self.cnf.append(list(sels.values()))
        self.cnf.extend(CardEnc.atmost(list(sels.values()),1,vpool=self.p,
                                       encoding=EncType.seqcounter).clauses)
        table=defaultdict(list)
        for i in group:
            banned,H = local(i)
            clauses={(-V("e",h,v),) for v in banned}
            for k,ms in H.items():
                if k is not None and ((k[0]<=2) != (h==0)): continue
                suffix=() if k is None else (V("f",h,*k),)
                for m in ms:
                    lits=[]
                    while m:
                        low=m&-m
                        lits.append(V("e",h,low.bit_length()-1))
                        m-=low
                    clauses.add(tuple(lits)+suffix)
            for cl in sorted(clauses): table[cl].append(i)
        groups=defaultdict(list)
        for cl,inds in table.items(): groups[tuple(inds)].append(cl)
        for inds,cls in groups.items():
            if len(inds)==len(group):
                self.cnf.extend(cls)
            elif min(len(inds),len(cls))<=2:
                self.cnf.extend([[-sels[i],*cl] for i in inds for cl in cls])
            else:
                g=V("g",h,inds)
                self.cnf.extend([[-sels[i],g] for i in inds])
                self.cnf.extend([[-g,*cl] for cl in cls])
        u,m,v=size
        for a,b,c in product(range(u),range(m),range(v)):
            self.cnf.append([-V("e",h,5*a+b),-V("e",h,25+5*b+c),V("p",h,a,c)])
        # In the transitive closure, every antichain is blue, hence width <=5.
        # A cover by five chains has at least four disjoint chains of size 3.
        # Each such chain has actual red edges on both steps (height <=3).
        mat=[[V("match",h,a,c) for c in range(v)] for a in range(u)]
        for a,c in product(range(u),range(v)):
            self.cnf.append([-mat[a][c],V("p",h,a,c)])
        for row in mat+list(zip(*mat)):
            self.cnf.extend([[-x,-y] for x,y in C(row,2)])
        self.cnf.extend(CardEnc.atleast(sum(mat,[]),4,vpool=self.p,
                                        encoding=EncType.seqcounter).clauses)
    def cut(self):
        V=self.V
        l,r=self.sizes
        for t in (0,2):
            s=2-t
            X=lambda i,j:V("x",t,i,j)
            for a,f in product(range(l[t]),range(r[s])):
                self.cnf.append([X(a,f),-V("f",1,4,s,f)])
            for a,b in C(range(l[t]),2):
                for f in range(r[s]):
                    self.cnf.append([X(a,f),X(b,f),-V("f",0,2,t,b)])
                    for e in range(f):
                        self.cnf.append([X(a,f),X(b,f),X(b,e),-V("f",1,3,s,e)])
            for a,b,c in C(range(l[t]),3):
                for e,f in C(range(r[s]),2):
                    p=[X(a,f),X(b,f),X(b,e),X(c,e)]
                    self.cnf.append(p+[-V("f",0,1,t,c)])
                    self.cnf.extend([p+[X(c,d)] for d in range(e)])
        for a,c,d,f in product(range(l[0]),range(l[2]),range(r[0]),range(r[2])):
            self.cnf.append([-V("p",0,a,c),-V("p",1,d,f),-V("x",0,a,f),-V("x",2,c,d)])
    def verify(self,model):
        pos=set(x for x in model if x>0)
        i,j=(next(i for i,s in sels.items() if s in pos) for sels in self.sel)
        w=W[i]+W[j]
        o=[w[14*(i//14):i].count(w[i]) for i in range(28)]
        def col(a,b):
            t,s=w[a],w[b]
            if a//14==b//14:
                if s<=t: return False
                if s==t+2: return True
                return self.V("e",a//14,25*t+5*o[a]+o[b]) in pos
            return abs(t-s)!=2 or self.V("x",t,o[a],o[b]) in pos
        rows=[sum(1<<(b-a-1) for b in range(a+1,28) if col(a,b)) for a in range(28)]
        def red(a,b): return rows[a]>>(b-a-1)&1
        nr=nb=n=0
        for a,b,c,d,e,f in C(range(28),6):
            n+=1
            nr+=red(a,b)*red(b,c)*red(c,d)*red(d,e)*red(e,f)*red(a,f)
            nb+=not any((red(a,f),red(b,f),red(b,e),red(c,e),red(c,d)))
        print("Word indices",i,j,"six-sets/red MC6/blue AP6",n,nr,nb,flush=True)
        assert (n,nr,nb)==(376740,0,0)
        print("Red rows:"," ".join(f"{z:x}" for z in rows),flush=True)

t0=monotonic()
for widx in range(len(W)): local(widx)
decided=0
for l,r in sorted(product(G,repeat=2),key=lambda p:len(G[p[0]])*len(G[p[1]])):
    I=Instance(l,r)
    t=monotonic()
    with Solver(name="g4",bootstrap_with=I.cnf) as s:
        ok=None
        while monotonic()-t<22 and ok is None:
            s.conf_budget(3000)
            ok=s.solve_limited()
        print("Sizes",l,r,"pairs",len(G[l])*len(G[r]),"vars/clauses",I.p.top,len(I.cnf),
              "decision",ok,"conflicts",s.accum_stats()["conflicts"],"sec",round(monotonic()-t,2),
              flush=True)
        if ok:
            I.verify(s.get_model())
            break
        if ok is False: decided+=len(G[l])*len(G[r])
print("UNSAT word pairs in complete group decisions (proof replay pending):",decided,
      "total seconds",round(monotonic()-t0,2),flush=True)
```
