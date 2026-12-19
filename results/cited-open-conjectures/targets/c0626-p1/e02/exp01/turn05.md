```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
from math import prod
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

E = list(combinations(range(7), 2))
idx = {e:i for i,e in enumerate(E)}
def lit(i,x): return 2*i+x

def coeffs(m):
    a = [1]
    for _ in range(m):
        a = [sum(a[i-j] for j in range(3) if 0 <= i-j < len(a))
             for i in range(len(a)+2)]
    return a
R, B = coeffs(21), coeffs(4)

# Direct integer oracle. Residual degree demands are multiples of 3,
# and the sum of the seven demands is twice the selected residual length.
demands = defaultdict(list)
for u in product(range(5), repeat=7):
    if sum(u)%2 or sum(u)>24:
        continue
    t = sum(u)//2
    if max(u)>t:
        continue
    demands[t,tuple(v%3 for v in u[:3])].append(tuple(3*v for v in u))

@lru_cache(None)
def allocations(n,b):
    if not b:
        return ((),) if n==0 else ()
    return tuple((v,)+w for v in range(max(0,n-sum(b[1:])), min(n,b[0])+1)
                 for w in allocations(n-v,b[1:]))

def oracle(cap, ds):
    @lru_cache(None)
    def f(i,d):
        if not d:
            return ()
        if any(v > sum(cap[idx[min(j,k),max(j,k)]] for k in range(i,7) if j!=k)
               for j,v in enumerate(d,i)):
            return None
        bounds = tuple(min(v,cap[idx[i,j]]) for j,v in enumerate(d[1:],i+1))
        for row in allocations(d[0],bounds):
            tail = f(i+1,tuple(v-x for v,x in zip(d[1:],row)))
            if tail is not None:
                return row+tail
        return None
    for d,y,z in ds:
        x = f(0,d)
        if x is not None:
            assert len(x)==21 and all(0<=v<=b for v,b in zip(x,cap))
            deg = tuple(sum(v for v,e in zip(x,E) if i in e) for i in range(7))
            assert deg==d and sum(x)+3*(sum(y)+sum(z))==36
            assert all((deg[i]+3*(sum(y)-y[i]+z[i]))%9==0 for i in range(3))
            assert all(v%3==0 for v in deg[3:])
            return x
    return None

rows=[]
for c in combinations_with_replacement(product(range(3),repeat=2),3):
    q=sum(a+b for a,b in c)
    if 8<=q<=12:
        w=len(set(permutations(c)))*prod(B[b] for a,b in c)*R[66-3*q]
        rows.append((q,c,w))
stats=defaultdict(Counter)
pool=defaultdict(set)
start=monotonic()
for q,c,w in sorted(rows):
    a,b=zip(*c)
    compatible={}
    for y in product(*(range(v+1) for v in a)):
        for z in product(*(range(v+1) for v in b)):
            sig=(12-sum(y)-sum(z),tuple((v-sum(y)-u)%3 for v,u in zip(y,z)))
            compatible[sig]=(y,z)
    ds=sorted(((d,y,z) for sig,(y,z) in compatible.items() for d in demands[sig]),
              key=lambda v:(sum(v[0]),sum(x*x for x in v[0]),v[0]))
    r=66-3*q
    card=CardEnc.atleast(list(range(1,43)),bound=r,top_id=42,encoding=EncType.totalizer)
    cls=card.clauses+[[-lit(i,2),lit(i,1)] for i in range(21)]
    for sig in compatible:
        cls.extend(pool[sig])
    imgs=[]
    for p in permutations(range(3)):
        for low in permutations(range(3,7)):
            f=p+low
            imgs.append((p,tuple(idx[tuple(sorted((f[u],f[v])))] for u,v in E)))
    it=0; status="timeout"
    with Solver(name='g4',bootstrap_with=cls) as s:
        while monotonic()-start<225:
            if not s.solve():
                status="excluded"
                break
            m=set(s.get_model())
            cap=tuple(int(lit(i,1) in m)+int(lit(i,2) in m) for i in range(21))
            assert sum(cap)>=r
            x=oracle(cap,ds)
            if x is None:
                status="no aggregate witness"
                print("inspect",c,cap,flush=True)
                break
            h=tuple(sum(v for v,e in zip(x,E) if j in e)//3%3 for j in range(3))
            for p,f in imgs:
                hh=tuple(h[p.index(j)] for j in range(3))
                sig=(sum(x)//3,hh)
                cut=tuple(sorted(-lit(f[i],v) for i,v in enumerate(x) if v))
                if cut not in pool[sig]:
                    pool[sig].add(cut)
                    if sig in compatible:
                        s.add_clause(cut)
            it+=1
    stats[q][status]+=1
    if status=="excluded":
        stats[q]["tables"]+=w
    stats[q]["oracle calls with witness"]+=it
    print("q",q,c,status,it,flush=True)
print("exact integer oracle summary",[(q,dict(v)) for q,v in sorted(stats.items())])
print("distinct signature-tagged cuts",sum(map(len,pool.values())))
```
