```python
from itertools import combinations, product
from collections import Counter
from pysat.solvers import Solver
from pathlib import Path

print("previous transfer source available:", Path("/home/runner/work/_temp/w/twoarc_rg2f885a/strip.py").is_file())

def disk(a, b, runs):
    k, m = a+b, sum(runs)
    x, y = k+m, k+m+1
    N = [set() for _ in range(y+1)]
    def edge(i,j):
        assert i != j
        N[i].add(j)
        N[j].add(i)
    for i in range(k):
        edge(i,(i+1)%k)
    for j in range(m):
        edge(k+j,k+(j+1)%m)
    pos = 0
    for i,n in enumerate(runs):
        for j in range(n+1):
            edge(i,k+(pos+j)%m)
        pos += n
    for i in range(a+1):
        edge(x,i)
    for i in range(a,k+1):
        edge(y,i%k)
    edge(x,y)
    assert a not in N[0] and x in N[y] and N[x]&N[y]=={0,a}
    assert sum(map(len,N))//2 == 3*len(N)-3-m
    return N,x,y

def lit(v,c):
    return 4*v+c+1

def clauses(N):
    C=[]
    for v,U in enumerate(N):
        C.append([lit(v,c) for c in range(4)])
        C.extend([-lit(v,i),-lit(v,j)] for i,j in combinations(range(4),2))
        for bad in combinations(range(4), min(3,len(U))-1):
            C.append([lit(u,c) for u in U for c in range(4) if c not in bad])
    return C

def test(a,b,r):
    N,x,y=disk(a,b,r)
    modes=[]
    witness=None
    with Solver(name="g4",bootstrap_with=clauses(N)) as s:
        for px,py,p,q in [(0,None,None,None),(0,0,None,None),
                           (0,1,None,None),(0,1,2,3),(0,0,1,2)]:
            pins=[lit(v,c) for v,c in ((x,px),(y,py),(0,p),(a,q)) if c is not None]
            ok=s.solve(assumptions=pins)
            modes.append(int(ok))
            if ok:
                model=set(s.get_model())
                f=[next(c for c in range(4) if lit(v,c) in model) for v in range(len(N))]
                assert all(len({f[t] for t in U})>=min(3,len(U)) for U in N)
                if witness is None:
                    witness=''.join(map(str,f))
    return tuple(modes),witness

# In the exhaustive part each exposed core vertex has 0,1,or 2 rim advances.
# The strict upper bound on a run avoids a repeated rim vertex in its fan.
hist=Counter()
orders=Counter()
examples={}
for a,b in [(2,2),(2,3),(2,4),(3,3),(3,4)]:
    for r in product(range(3), repeat=a+b):
        if sum(r)<4 or max(r)>=sum(r)-1:
            continue
        modes,f=test(a,b,r)
        hist[modes]+=1
        orders[a+b+sum(r)+2]+=1
        examples.setdefault(modes,(a,b,r,f))
        if not modes[0]:
            print("UNRESTRICTED FAILURE",a,b,r,flush=True)
            raise SystemExit
print("unrestricted,equal,distinct,xy-pq all different,equal hubs outside distinct pq:",dict(hist))
print("disk counts by order:",sorted(orders.items()))
print("first example per outcome:",examples)
r=(0,4,0,1,0,2,0,5,0,0,3,1,0,2,0,4,0,0,3)
print("long arcs a=9,b=10,r=",r,"modes and verified map:",test(9,10,r))
```
