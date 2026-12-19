```python
from pathlib import Path
import tempfile, sys
work = Path(tempfile.mkdtemp(prefix="mc3-ap14-"))
print("WORK", work, flush=True)
src = r'''
import itertools as it, random, time, math, hashlib
from pathlib import Path
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool, CNF

seed27 = int("80848680b2d21a4a5b52d94b6296c696c0b49fd2d825a4fb5a4f02d27d3f48007b40007964003f48000",16)
def decode(n,mask):
    a=np.zeros((n,n),dtype=bool)
    for k,(i,j) in enumerate(it.combinations(range(n),2)):
        a[i,j]=a[j,i]=bool(mask>>k&1)
    return a
def encode(a):
    return sum(int(a[i,j])<<k for k,(i,j) in enumerate(it.combinations(range(len(a)),2)))

# L[t,i,j] counts blue traversals on t vertices with extremes i,j
# starting i,j; R starts j,i. Only L is used to accept a full AP.
def tables(a,t):
    b=np.triu(~a,1)
    L={2:b.astype(np.int64)}; R={2:L[2]}
    for k in range(3,t+1):
        p,q=L[k-1],R[k-1]
        L[k]=b*(np.cumsum(q[::-1],axis=0)[::-1]-q)
        R[k]=b*(np.cumsum(p,axis=1)-p)
    return L,R
def paths(tab,t,limit,rng):
    L,R=tab
    pairs=list(zip(*np.nonzero(L[t])))
    if not pairs:return []
    found=set()
    for _ in range(2*limit):
        i,j=map(int,rng.choice(pairs)); walk=[i,j]
        for k in range(t,2,-1):
            if (t-k)%2==0:
                i=rng.choice([h for h in range(i+1,j) if R[k-1][h,j]])
                walk.append(i)
            else:
                j=rng.choice([h for h in range(i+1,j) if L[k-1][i,h]])
                walk.append(j)
        found.add(tuple(walk))
        if len(found)==limit:break
    return sorted(found)
def certificate(a):
    n=len(a)
    tri=sum(bool(a[i,j] and a[i,k] and a[j,k]) for i,j,k in it.combinations(range(n),3))
    L,_=tables(a,14)
    print("CERT n,red,degree histogram,tri,AP14,tuples,mask:",
          n,int(a.sum()//2),np.unique(a.sum(1),return_counts=True),tri,int(L[14].sum()),
          (math.comb(n,3),math.comb(n,14)),hex(encode(a)),flush=True)
    return tri==0 and not L[14].any()

class Rooted:
    def __init__(self,d):
        self.d=d; self.pool=p=IDPool()
        self.cl=[]; add=self.cl.append
        V=range(32); C=range(d); O=range(d,32)
        self.E={(u,v):p.id(("e",u,v)) for u,v in it.combinations(V,2)}
        # Q[x,j] means clique vertex j precedes outsider x.
        self.Q=Q={(x,j):p.id(("q",x,j)) for x in O for j in C}
        for x in O:
            for j in range(1,d):add([-Q[x,j],Q[x,j-1]])
        for x in range(d,31):
            for j in C:add([-Q[x,j],Q[x+1,j]])
        for i,j in it.combinations(C,2):add([-self.e(i,j)])
        for i,j,k in it.combinations(V,3):
            if j>=d:add([-self.e(i,j),-self.e(i,k),-self.e(j,k)])
        # With Delta=12, the first vertex of degree 12 is among the first
        # five positions, since total deficit is at most four.
        rootO=list(O) if d==13 else list(O)[:5]
        self.roots={x:p.id(("root",x)) for x in rootO}
        add(list(self.roots.values()))
        for x,r in self.roots.items():
            for j in C:add([-r,self.e(x,j)])
            for y in O:
                if y!=x:add([-r,-self.e(x,y)])
            if d==12:add([-r,-Q[x,4-(x-d)]])
        # Exact bidirectional unary sums for degrees.
        def merge(A,B):
            m,n=len(A),len(B)
            T=[p.id() for _ in range(m+n)]
            for i in range(m+1):
                for j in range(n+1):
                    s=i+j
                    if s:add(([-A[i-1]] if i else [])+([-B[j-1]] if j else [])+[T[s-1]])
                    if s<m+n:add(([A[i]] if i<m else [])+([B[j]] if j<n else [])+[-T[s]])
            return T
        self.deg=[]; deficits=[]
        for x in V:
            chunks=[[self.e(x,y)] for y in V if x!=y and not(x<d and y<d)]
            while len(chunks)>1:
                chunks=[merge(chunks[i],chunks[i+1]) if i+1<len(chunks) else chunks[i]
                        for i in range(0,len(chunks),2)]
            T=chunks[0];self.deg.append(T)
            add([-T[d]])
            lo=max(0,d-(32*d-380))
            if lo:add([T[lo-1]])
            deficits.extend(-v for v in T[lo:d])
        self.cl.extend(CardEnc.atmost(deficits,32*d-380,vpool=p,encoding=EncType.seqcounter).clauses)
        for X in it.combinations(O,14-d):
            for G in it.combinations_with_replacement(range(d+1),len(X)):
                seq=sorted([*C,*X],key=lambda v:2*v+1 if v<d else 2*G[X.index(v)])
                walk=tuple(seq[i//2 if i%2==0 else -(i//2)-1] for i in range(14))
                add(self.cut(seq,walk))
        self.base=len(self.cl)
    def e(self,x,y):return self.E[min(x,y),max(x,y)]
    def cut(self,seq,walk):
        d=self.d; guard=[]
        for a,b in zip(seq,seq[1:]):
            if a<d<=b:guard.append(-self.Q[b,a])
            if b<d<=a:guard.append(self.Q[a,b])
        return guard+[self.e(a,b) for a,b in zip(walk,walk[1:]) if max(a,b)>=d]
    def separate(self,model,rng):
        pos={v for v in model if v>0};d=self.d
        gap={x:sum(self.Q[x,j] in pos for j in range(d)) for x in range(d,32)}
        order=sorted(range(32),key=lambda x:2*x+1 if x<d else 2*gap[x])
        a=np.zeros((32,32),dtype=bool)
        for i,j in it.combinations(range(32),2):
            a[i,j]=a[j,i]=self.e(order[i],order[j]) in pos
        tab=tables(a,14); total=int(tab[0][14].sum())
        W=paths(tab,14,100,rng)
        cuts=[self.cut([order[t] for t in sorted(w)],[order[t] for t in w]) for w in W]
        assert all(not any(z in pos if z>0 else -z not in pos for z in c) for c in cuts)
        return a,total,cuts
    def initial_run(self,folder,seconds):
        start=time.monotonic(); rng=random.Random(self.d); rounds=0; best=None;status=None
        with Solver(name="cadical195",bootstrap_with=self.cl) as s:
            while time.monotonic()-start<seconds:
                s.conf_budget(1800)
                status=s.solve_limited()
                if status is None:continue
                if status is False:break
                a,n,cuts=self.separate(s.get_model(),rng)
                if best is None or n<best:best=n
                if not n:
                    assert certificate(a);break
                for c in cuts:s.add_clause(c)
                self.cl.extend(cuts);rounds+=1
        path=folder/("deg%d.cnf"%self.d)
        CNF(from_clauses=self.cl).to_file(str(path))
        print("ROOT",self.d,"vars/base/cuts",self.pool.top,self.base,len(self.cl)-self.base,
              "separated models",rounds,"least AP14",best,
              "result","UNSAT-needs-proof" if status is False else "SAT" if best==0 else "OPEN",
              "CNF SHA256",hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
        return best==0

def twin_search(base,tag,seconds=12):
    # A restricted accelerator only. Keep the 27 vertices and double any
    # five distinct vertices. Each separated AP gives a cut on just those
    # vertices whose *two* occurrences it actually used.
    n=len(base); rng=random.Random(314159)
    c=CardEnc.equals(list(range(1,n+1)),5,encoding=EncType.seqcounter)
    t0=time.monotonic(); rounds=nc=0
    with Solver(name="g4",bootstrap_with=c.clauses) as s:
        while time.monotonic()-t0<seconds:
            if not s.solve():
                print("TWIN",tag,"restricted UNSAT",rounds,nc,flush=True);return False
            plus=set(s.get_model())&set(range(1,n+1))
            idx=[x for x in range(n) for _ in range(1+(x+1 in plus))]
            a=base[np.ix_(idx,idx)];tab=tables(a,14)
            if not tab[0][14].any():
                print("TWIN",tag,"doubled (1-based)",sorted(plus),flush=True)
                assert certificate(a);return True
            used=set()
            for w in paths(tab,14,30,rng):
                v=[idx[i]+1 for i in w]
                used.add(tuple(sorted(-x for x in set(v) if v.count(x)==2)))
            for cut in used:s.add_clause(list(cut))
            nc+=len(used);rounds+=1
    print("TWIN",tag,"open",rounds,nc,flush=True)
    return False
'''
(work/"experiment.py").write_text(src)
sys.path.insert(0,str(work))
from experiment import *
base=decode(27,seed27)
t=tables(base,14)[0]
print("SEED red/blue AP11..14 counts",int(base.sum()//2),[int(t[i].sum()) for i in range(11,15)],flush=True)
assert not t[12].any()
for d in (13,12):
    r=Rooted(d)
    if r.initial_run(work,34):break
else:
    safe=[(i,j) for i,j in it.combinations(range(27),2) if not base[i,j] and not (base[i]&base[j]).any()]
    classes={}
    for i,row in enumerate(base):classes.setdefault(row.tobytes(),[]).append(i+1)
    print("SEED twin classes (1-based)",list(classes.values()),"addable red edges",len(safe),flush=True)
    for trial in range(5 if safe else 1):
        a=base.copy()
        if trial:
            edges=safe.copy();random.Random(trial).shuffle(edges)
            for i,j in edges:
                if not(a[i]&a[j]).any():a[i,j]=a[j,i]=True
        if twin_search(a,trial):break
```
