```python
import itertools as it
import hashlib, threading, time
from collections import Counter
import numpy as np
from pysat.card import ITotalizer
from pysat.solvers import Solver

# How far is the 16-pair family from a counterexample? Minimize the number
# of simultaneous (3,3) vertices subject to exact expansion and minimality.
n = 16
cells = [(range(6),range(5)), (range(6,11),range(5,11)),
         (range(11,16),range(11,16))]
ports = [[(cells[a][0][i],cells[(a+1)%3][1][i]) for i in range(z)]
         for a,z in enumerate((4,3,3))]
P = set(sum(ports,[]))
E0 = [(i,j) for L,R in cells for i in L for j in R]
allE = set(E0) | P
ix = {e:k for k,e in enumerate(E0)}
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def mask(g):
    return sum(1<<i for i in g)
def unions(rows):
    a=[0]
    for r in rows:
        a += [x|r for x in a]
    return a
def trans(B):
    return [mask(i for i,row in enumerate(B) if row>>j&1) for j in range(len(B))]
rows=[mask(j for k,j in allE if k==i) for i in range(n)]
cols=trans(rows)
rb=[mask(k for k,(a,b) in enumerate(E0) if a==i) for i in range(n)]
cb=unions([mask(k for k,(a,b) in enumerate(E0) if b==j) for j in range(n)])
pn=unions([mask(j for a,j in P if a==i) for i in range(n)])
ts=[np.array([t for t in range(1<<n) if t.bit_count()==k],dtype=np.int32)
    for k in range(n+1)]
o=np.array([mask(i for i,r in enumerate(rows) if (r&~t).bit_count()>=4)
            for t in range(1<<n)],dtype=np.int32)
oks=[o[t] for t in ts]
catalog=set()
for u in range(1,1<<n):
    k=14-u.bit_count()
    if k<=0:
        continue
    f=pn[u]|mask(j for j,r in enumerate(cols) if (r&~u).bit_count()<4)
    t=ts[k]
    for tt in t[((t&f)==0)&((oks[k]&u)==u)]:
        catalog.add(sum(rb[i]&cb[int(tt)] for i in bits(u)))
catalog=sorted(catalog)
assert catalog and 0 not in catalog
cs=[mask(ix[i,j] for i in L for j in R) for L,R in cells]
print("all distinct eligible internal rectangle masks by cell support",
      Counter(tuple(a for a,c in enumerate(cs) if c&m) for m in catalog),flush=True)

def direct(B,J):
    inv={j:i for i,j in enumerate(J)}
    A=[mask(inv[j] for j in bits(r) if j!=J[i]) for i,r in enumerate(B)]
    full=(1<<n)-1
    ds=[mask(q) for k in range(3) for q in it.combinations(range(n),k)]
    def reaches(R,alive):
        seen=alive&-alive
        while True:
            x=seen
            for i in bits(seen):
                x|=R[i]
            x&=alive
            if x==seen:
                return x==alive
            seen=x
    def passes(R):
        T=trans(R)
        return sum(reaches(R,full^s) and reaches(T,full^s) for s in ds)
    assert passes(A)==137
    T=trans(A)
    both=[i for i in range(n) if A[i].bit_count()==T[i].bit_count()==3]
    for i,r in enumerate(A):
        for j in bits(r):
            A[i]^=1<<j
            assert passes(A)<137,(i,j)
            A[i]^=1<<j
    return A,both

def build(q):
    top=0
    f=[]
    def new():
        nonlocal top
        top+=1
        return top
    def bounds(v,lo,hi,gate=()):
        if lo:
            f.extend([*gate,*a] for a in it.combinations(v,len(v)-lo+1))
        if hi<len(v):
            f.extend([*gate,*(-x for x in a)] for a in it.combinations(v,hi+1))
    use=set(ports[0][:q+1]+ports[1][:q]+ports[2][:q])
    e=[new() for _ in E0]
    m=[new() for _ in E0]
    hi=[[new() for _ in range(n)] for _ in range(2)]
    y=[new() for _ in range(n)]
    for d in (0,1):
        for i in range(n):
            ids=[k for k,t in enumerate(E0) if t[d]==i]
            h=hi[d][i]
            p=4-int(any(t[d]==i for t in P))
            v=[e[k] for k in ids]
            bounds(v,p,len(v))
            bounds(v,p+1,len(v),(-h,))
            bounds(v,0,p,(h,))
            k=int(not any(t[d]==i for t in use))
            bounds([m[j] for j in ids],k,k)
    for i,j in sorted(use):
        f.append([hi[0][i],hi[1][j],y[i]])
    W=[[] for _ in E0]
    for r in catalog:
        v=[e[k] for k in bits(r)]
        f.append(v)
        w=new()
        bounds(v,0,1,(-w,))
        for k in bits(r):
            W[k].append(w)
    for k,(i,j) in enumerate(E0):
        f.extend(([-m[k],e[k]],[-m[k],hi[0][i],hi[1][j],y[i]],
                  [-e[k],m[k],-hi[0][i],-hi[1][j],*W[k]]))
    # Every port edge is marked by a tight left set: cell 0, cells 0+1,
    # or cell 2 respectively. Verify their maximal neighborhoods as well.
    for group,U in zip(ports,[set(cells[0][0]),set(cells[0][0])|set(cells[1][0]),set(cells[2][0])]):
        N={b for a,b in allE if a in U}
        assert len(N)==len(U)+3 and all(sum((u,j) in allE for u in U)==1 for i,j in group)
    with ITotalizer(lits=y,ubound=n,top_id=top) as c:
        f.extend(c.cnf.clauses)
        rhs=list(c.rhs)
    return f,rhs,e,m,use

def run(q):
    f,rhs,e,m,use=build(q)
    print("q",q,"input",hashlib.sha256(repr(f).encode()).hexdigest()[:20],flush=True)
    lo,hi=0,17
    best=None
    stop=time.monotonic()+49
    with Solver(name='g4',bootstrap_with=f) as s:
        while lo<hi:
            b=16 if hi==17 else (lo+hi-1)//2
            remaining=stop-time.monotonic()
            if remaining<=0:
                break
            alarm=threading.Timer(remaining,s.interrupt)
            alarm.start()
            try:
                ans=s.solve_limited(assumptions=[] if b==16 else [-rhs[b]],expect_interrupt=True)
            finally:
                alarm.cancel()
                alarm.join()
            if ans is None:
                break
            if not ans:
                lo=b+1
                print(" UNSAT budget",b,flush=True)
                continue
            model=set(s.get_model())
            graph=P|{t for k,t in enumerate(E0) if e[k] in model}
            match=use|{t for k,t in enumerate(E0) if m[k] in model}
            B=[mask(j for a,j in graph if a==i) for i in range(n)]
            J=[dict(match)[i] for i in range(n)]
            T=trans(B)
            cost=sum(B[i].bit_count()==T[j].bit_count()==4 for i,j in enumerate(J))
            assert lo<=cost<=b
            hi=cost
            best=B,J
            print(" SAT actual joint",hi,flush=True)
    print("q",q,"rigorous interval",lo,hi,flush=True)
    if best:
        A,V=direct(*best)
        assert len(V)==hi
        print(" attainer B,M",*best,"A,joint",A,V,flush=True)
    return lo,hi

for q in range(4):
    run(q)
```
