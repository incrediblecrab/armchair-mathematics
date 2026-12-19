```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
from hashlib import sha256
import gzip, shutil, subprocess
from pysat.solvers import Glucose4, Minisat22
from pysat.card import ITotalizer

# Generate, save, and independently replay in the SAME run.
work = Path(mkdtemp(prefix="r66-checked-"))
print("artifacts", work, flush=True)
N, T = 27, 352
V = range(N)
pairs = list(combinations(V, 2))
idx = {p: i for i,p in enumerate(pairs,1)}
def E(i,j): return idx[min(i,j),max(i,j)]

class CNF:
    def __init__(self):
        self.n, self.cs = T, [[T]]
    def var(self):
        self.n += 1
        return self.n
    def add(self,*c):
        if T not in c:
            self.cs.append([x for x in c if x != -T])
    def copy(self):
        f = CNF()
        f.n, f.cs = self.n, self.cs.copy()
        return f

def th(a,k): return a[k] if k<len(a) else -T

def tally(f,ls):
    if len(ls)==1: return [T,ls[0]]
    n = len(ls)
    a,b = tally(f,ls[:n//2]),tally(f,ls[n//2:])
    c = [T]+[f.var() for x in ls]
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            if i+j: f.add(-x,-y,c[i+j])
            if i+j<n: f.add(th(a,i+1),th(b,j+1),-c[i+j+1])
    return c

def gate(f,z,a,b,c):
    f.add(-a,z); f.add(-b,-c,z); f.add(-z,a,b); f.add(-z,a,c)

def base(d):
    f = CNF()
    S, rank = [], {}
    def r(s,i,j,k):
        if k<=1: return T
        if k>min(5,j-i+1): return -T
        return rank[s,i,j,k]
    for l in range(1,N):
        for i in range(N-l):
            j=i+l
            e=E(i,j)
            for s in (0,1):
                for k in range(2,min(5,l+1)+1):
                    rank[s,i,j,k]=f.var()
            for k in range(2,min(6,l+1)+1):
                gate(f,r(0,i,j,k),r(0,i+1,j,k),-e,r(1,i,j-1,k-1))
                gate(f,r(1,i,j,k),r(1,i,j-1,k),-e,r(0,i+1,j,k-1))
            for h in range(1,min(3,l-2)+1):
                z=f.var()
                S.append(z)
                for t in range(1,min(5,l)-h):
                    f.add(e,-r(1,i,j-1,t+h+1),r(0,i+1,j,t+1),z)
                    f.add(e,-r(0,i+1,j,t+h+1),r(1,i,j-1,t+1),z)
    for j in V:
        S.extend(-r(0,0,j,k) for k in range(2,min(5,j+1)+1))
        S.extend(-r(1,j,N-1,k) for k in range(2,min(5,N-j)+1))
    A,B={},{}
    for l in range(2,N):
        for i in V:
            j=(i+l)%N
            A[i,j]=f.var()
            for h in range(1,l):
                k=(i+h)%N
                f.add(-E(i,k),-E(k,j),A[i,j])
            if l>=3:
                B[i,j]=f.var()
                for h in range(2,l):
                    k=(i+h)%N
                    f.add(-A[i,k],-E(k,j),B[i,j])
                for h in range(1,l-1):
                    k=(i+h)%N
                    f.add(-E(i,k),-A[k,j],B[i,j])
    for i,j in pairs:
        if (i,j) in B and (j,i) in B: f.add(-B[i,j],-B[j,i])
    q=N-1-d
    deg=[]
    for i in V:
        a=tally(f,[-E(i,j) for j in V if i!=j])
        deg.append(a)
        f.add(a[q])
        S.extend(a[q+1:])
    budget=N*d-506
    with ITotalizer(lits=S,ubound=budget,top_id=f.n) as c:
        f.n=max(c.top_id,f.n)
        f.cs.extend(c.cnf.clauses)
        f.add(-c.rhs[budget])
    return f,deg

def mark(core,deg,d,v):
    f=core.copy()
    f.add(-deg[v][N-d])
    us=[(v+h)%N for h in range(1,N)]
    lab={}
    for u in us:
        a=[f.var() for _ in range(4)]
        lab[u]=a
        f.add(-E(u,v),*a)
        for x in a: f.add(-x,E(u,v))
        for x,y in combinations(a,2): f.add(-x,-y)
    for t,u in enumerate(us):
        for h in range(4):
            support=[]
            for p in us[:t]:
                for k in range(h,4): f.add(-lab[p][k],-lab[u][h],-E(p,u))
                if h:
                    w=f.var()
                    f.add(-w,lab[p][h-1]); f.add(-w,E(p,u))
                    support.append(w)
            if h: f.add(-lab[u][h],*support)
    P=[[[T] for _ in range(4)]]
    for u in us:
        nxt=[]
        for h in range(4):
            a,x=P[-1][h],lab[u][h]
            b=[T]+[f.var() for _ in range(min(5,len(a)))]
            for k in range(1,len(b)): gate(f,b[k],th(a,k),x,a[k-1])
            f.add(-th(a,5),-x)
            nxt.append(b)
        P.append(nxt)
    for a in P[-1]: f.add(a[5 if d==20 else 4])
    for row in P[1:-1]:
        for lo,hi in combinations(range(4),2):
            for k in range(1,len(row[hi])):
                f.add(-P[-1][lo][5],-row[hi][k],th(row[lo],k))
                f.add(-row[hi][k],th(row[lo],k-1))
    return f

def recount(m):
    pos=set(x for x in m if 0<x<T)
    def b(x,y): return E(x,y) in pos
    n=0
    hits=[0,0,0]
    for a,b1,c,d,e,g in combinations(V,6):
        n+=1
        for h,p in enumerate(((a,g,b1,e,c,d),(g,a,e,b1,d,c))):
            hits[h]+=all(not b(x,y) for x,y in zip(p,p[1:]))
        hits[2]+=all(b(x,y) for x,y in ((a,b1),(b1,c),(c,d),(d,e),(e,g),(g,a)))
    print("mask",hex(sum(1<<(x-1) for x in pos)), "blue",len(pos),
          "subsets",n,"least/greatest/blue hits",hits,flush=True)
    assert n==296010 and hits==[0,0,0]

def prove(f,d,v):
    tag=f"d{d}-v{v}"
    start=monotonic()
    with Glucose4(bootstrap_with=f.cs,with_proof=True) as g:
        if g.solve():
            recount(g.get_model())
            return False
        proof=g.get_proof()
    solved=monotonic()
    # Do not rely on the solver's UNSAT flag. Each accepted addition
    # follows by unit propagation under its negation. Stop once a
    # justified addition causes a level-zero propagation conflict.
    kept=[]
    with Minisat22(bootstrap_with=f.cs) as s:
        for i,line in enumerate(proof+["0"],1):
            if line.startswith("d "): continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            ok,_=s.propagate(assumptions=[-x for x in c])
            if ok: raise RuntimeError((tag,"not RUP",i,c))
            kept.append(line)
            if not s.add_clause(c,no_return=False):
                if c: kept.append("0")
                break
        else: raise RuntimeError((tag,"missing terminal conflict"))
    text=("\n".join(kept)+"\n").encode()
    cnf=(f"p cnf {f.n} {len(f.cs)}\n"+"".join(
        " ".join(map(str,c))+" 0\n" for c in f.cs)).encode()
    (work/(tag+".cnf.gz")).write_bytes(gzip.compress(cnf,compresslevel=1,mtime=0))
    (work/(tag+".rup.gz")).write_bytes(gzip.compress(text,compresslevel=1,mtime=0))
    print(tag,"RUP checked",len(kept),"solve/replay+save seconds",
          round(solved-start,2),round(monotonic()-solved,2),
          "rup sha256",sha256(text).hexdigest(),flush=True)
    return True

# In the degree-19 case the eight vertices 9,10,11,12,14,15,16,17
# cannot ALL have degree <=18: that would give degree sum <=505.
# Reversal therefore reduces that entire case to just four branches.
schedule=[(19,10),(20,6),(19,9),(19,11),(19,12)]
schedule += [(20,v) for v in (13,7,5,9,12,3,8,11,10,4,0,1,2)]
cores={d:base(d) for d in (19,20)}
done=[]
for d,v in schedule:
    if not prove(mark(*cores[d],d,v),d,v): break
    done.append((d,v))
print("verified cover",done,flush=True)
```
