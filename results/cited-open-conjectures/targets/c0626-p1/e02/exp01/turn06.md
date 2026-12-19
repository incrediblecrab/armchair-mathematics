```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from math import comb, prod
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Close the capacity-box issue on the SAME K7 support. Three whole triples
# on low-low edges give a 9-zero; one or two such triples need not.
# Keep their total F explicitly rather than assuming every low-low cap <= 2.
E = tuple(combinations(range(7), 2))
idx = {e:i for i,e in enumerate(E)}
def lit(i,v): return 2*i+v

@lru_cache(None)
def force(parts):
    sums = {0}
    for v in parts:
        sums |= {s+v for s in sums}
    if 4 in sums:
        return True
    return (66-9*sum(parts) >= 39 and
            all(force(tuple(sorted(parts+(v,)))) for v in (1,2,3,4)))
assert force((1,))

def coeffs(m):
    a = [1]
    for _ in range(m):
        a = [sum(a[i-j] for j in range(3) if 0 <= i-j < len(a))
             for i in range(len(a)+2)]
    return a
R, B = coeffs(21), coeffs(4)

@lru_cache(None)
def alloc(n,b):
    if not b:
        return ((),) if n==0 else ()
    return tuple((v,)+w for v in range(max(0,n-sum(b[1:])),min(n,b[0])+1)
                 for w in alloc(n-v,b[1:]))

dem = defaultdict(list)
for u in product(range(5),repeat=7):
    n = sum(u)
    if n%2==0 and n<=24 and 2*max(u)<=n:
        dem[n//2,tuple(v%3 for v in u[:3])].append(tuple(3*v for v in u))

def oracle(cap,ds):
    @lru_cache(None)
    def f(i,d):
        if not d:
            return ()
        if any(v>sum(cap[idx[min(j,k),max(j,k)]] for k in range(i,7) if k!=j)
               for j,v in enumerate(d,i)):
            return None
        b = tuple(min(v,cap[idx[i,j]]) for j,v in enumerate(d[1:],i+1))
        for row in alloc(d[0],b):
            tail = f(i+1,tuple(v-x for v,x in zip(d[1:],row)))
            if tail is not None:
                return row+tail
        return None
    for d,(y,z,t) in ds:
        x = f(0,d)
        if x is None:
            continue
        assert all(0<=v<=b for v,b in zip(x,cap)) and len(x)==21
        deg = tuple(sum(v for v,e in zip(x,E) if i in e) for i in range(7))
        assert deg==d and sum(x)+3*(sum(y)+sum(z)+t)==36
        assert all((deg[i]+3*(sum(y)-y[i]+z[i]))%9==0 for i in range(3))
        assert all(v%3==0 for v in deg[3:])
        return x
    return None

imgs = []
for p in permutations(range(3)):
    for l in permutations(range(3,7)):
        f = p+l
        imgs.append(tuple(idx[tuple(sorted((f[u],f[v])))] for u,v in E))

rows = []
for F in range(3):
    for c in combinations_with_replacement(product(range(3),repeat=2),3):
        q = F+sum(a+b for a,b in c)
        r = 66-3*q
        if not 0<=r<=42:
            continue
        w = (len(set(permutations(c)))*prod(B[b] for a,b in c)
             *comb(F+5,5)*R[r])
        rows.append((F,q,c,r,w))
print("classes and labeled tables without immediate triple 9-zero:",
      [(F,sum(row[0]==F for row in rows),sum(row[4] for row in rows if row[0]==F))
       for F in range(3)],flush=True)

pool = defaultdict(set)
seeds = []
stats = defaultdict(Counter)
start = monotonic()
for F,q,c,r,w in sorted(rows):
    a,b = zip(*c)
    ok = {}
    for y in product(*(range(v+1) for v in a)):
        for z in product(*(range(v+1) for v in b)):
            for t in range(F+1):
                sig = (12-sum(y)-sum(z)-t,tuple((v-sum(y)-u)%3 for v,u in zip(y,z)))
                ok[sig] = (y,z,t)
    ds = sorted(((d,yzt) for sig,yzt in ok.items() for d in dem[sig]),
                key=lambda v:(sum(v[0]),sum(x*x for x in v[0]),v[0]))
    card = CardEnc.atleast(list(range(1,43)),bound=r,top_id=42,encoding=EncType.totalizer)
    cls = card.clauses+[[-lit(i,2),lit(i,1)] for i in range(21)]
    for sig in ok:
        cls.extend(pool[sig])
    status = "budget"
    with Solver(name='g4',bootstrap_with=cls) as s:
        while monotonic()-start<225:
            if not s.solve():
                status = "excluded"
                break
            m = set(s.get_model())
            cap = tuple(int(lit(i,1) in m)+int(lit(i,2) in m) for i in range(21))
            assert sum(cap)>=r
            x = oracle(cap,ds)
            if x is None:
                status = "uncut model"
                print("inspect",F,c,cap,flush=True)
                break
            seeds.append(''.join(map(str,x)))
            for f in imgs:
                v = [0]*21
                for i,j in enumerate(f):
                    v[j] = x[i]
                deg = tuple(sum(t for t,e in zip(v,E) if k in e) for k in range(7))
                assert all(t%3==0 for t in deg)
                sig = (sum(v)//3,tuple(t//3%3 for t in deg[:3]))
                cut = tuple(-lit(i,t) for i,t in enumerate(v) if t)
                if cut not in pool[sig]:
                    pool[sig].add(cut)
                    if sig in ok:
                        s.add_clause(cut)
    stats[F][status] += 1
    if status=="excluded":
        stats[F]["tables"] += w
print("exact class results:",[(F,dict(v)) for F,v in sorted(stats.items())])
print("residual witness orbit representatives in lexicographic K7 edge order:",seeds)
print("distinct cuts:",sum(map(len,pool.values())))
total = comb(86,20)
remaining = sum(row[4] for row in rows)
print("unrestricted labeled length-66 tables:",total,
      "immediate 9-zero:",total-remaining,
      "covered by exact residual cuts:",sum(v['tables'] for v in stats.values()))
```
