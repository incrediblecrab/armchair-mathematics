```python
from functools import lru_cache
from math import gcd
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Minisat22

@lru_cache(None)
def upper(n):
    if n == 1:
        return 0
    return max(5*n//8, (n-1)//3 + upper(n//2))

@lru_cache(None)
def repeated(n):
    edges = set()
    for x in range(1,n):
        for z in range(1,n):
            e = tuple(sorted({x,z,2*x % n,(x+z) % n,(2*x+z) % n}))
            if 0 not in e:
                edges.add(e)
    return [[-1-v for v in e] for e in sorted(edges, key=lambda e:(len(e),e))]

def bad_edges(n,A,limit):
    b = sum(1<<x for x in A)
    mask = (1<<n)-1
    shift = [((b>>x)|(b<<(n-x))) & mask for x in range(n)]
    found = set()
    for x in sorted(A):
        for y in sorted(A):
            p = (x+y)%n
            if y<x or p not in A:
                continue
            zs = b & shift[x] & shift[y] & shift[p] & (-1<<y)
            while zs:
                bit = zs & -zs
                z = bit.bit_length()-1
                found.add(tuple(sorted({x,y,z,p,(x+z)%n,(y+z)%n,(p+z)%n})))
                if len(found) >= limit:
                    return found
                zs -= bit
    return found

def run(q,m,dodd,sec):
    n = q*m
    k = 5*n//8+1
    cases = list(range(k-upper(n//2),(n-1)//3+1))
    pool = IDPool(start_from=n+1)
    cnf = [[-1]]
    for r in range(q):
        d = dodd if r%2 else 1
        order = [1+r+q*(pow(d,-1,m)*j % m) for j in range(m)]
        starts = [pool.id() for v in order]
        for j,v in enumerate(order):
            cnf.append([order[j-1],-v,starts[j]])
        cnf.extend(CardEnc.atmost(starts,1,vpool=pool,encoding=EncType.seqcounter).clauses)
        if r==1:
            # Multiplication by 1+q*h, h divisible by m/gcd(m,q),
            # preserves all orders up to rotation and sends t to t+h here.
            step = m//gcd(q,m)
            cnf.extend([[-starts[j]] for j in range(step,m)])
    top = pool.top
    rhs = {}
    for parity in [0,1]:
        vs = [-1-x for x in range(parity,n,2)]
        with ITotalizer(lits=vs,ubound=len(vs),top_id=top) as t:
            cnf.extend(t.cnf.clauses)
            rhs[parity] = list(t.rhs)
            top = t.top_id
    rounds = extra = 0
    discharged = []
    ts = monotonic()
    with Minisat22(bootstrap_with=repeated(n)+cnf) as s:
        timer = Timer(sec,s.interrupt)
        timer.daemon = True
        timer.start()
        try:
            for o in cases:
                # A size-k window union has some such o. Lower bounds suffice.
                ass = [-rhs[1][n//2-o],-rhs[0][n//2-(k-o)]]
                while monotonic()-ts < sec:
                    ans = s.solve_limited(assumptions=ass,expect_interrupt=True)
                    if ans is False:
                        discharged.append(o)
                        break
                    if ans is None:
                        break
                    A = {v-1 for v in s.get_model() if 1<=v<=n}
                    rounds += 1
                    bad = bad_edges(n,A,1500)
                    if not bad:
                        pars = []
                        for r in range(q):
                            d = dodd if r%2 else 1
                            J = {d*t%m for t in range(m) if r+q*t in A}
                            a = next((j for j in J if (j-1)%m not in J),0)
                            assert J == {(a+j)%m for j in range(len(J))}
                            pars.append((d,a,len(J)))
                        # Independent literal definition, including repeated generators.
                        count = sum(all(v%n in A for v in (x+y,x+z,y+z,x+y+z))
                                    for x in A for y in A for z in A)
                        assert len(A)>=k and count==0
                        print("FOUND q,M,N,size,ordered_count,parameters",q,m,n,len(A),count,pars,flush=True)
                        return True
                    extra += len(bad)
                    for e in sorted(bad):
                        s.add_clause([-1-v for v in e])
                if o not in discharged:
                    break
        finally:
            timer.cancel()
            timer.join()
    print("q M relative_d target",q,m,dodd,k,
          "UNSAT_odd_cases",discharged,"unresolved",sorted(set(cases)-set(discharged)),
          "models extra_edges seconds",rounds,extra,round(monotonic()-ts,2),flush=True)
    return False

# d and -d give the same collection of circular intervals. A common odd
# dilation makes the even slope 1, leaving just the relative odd slope.
jobs = [(q,m,d,10) for q,m in [(8,8),(16,4),(8,16),(16,8)]
        for d in range(1,m//2,2)]
for d in [3,1,5,7,9,11,13,15]:
    jobs.append((8,32,d,15))
    if d<8:
        jobs.append((16,16,d,19))
start = monotonic()
for q,m,d,budget in jobs:
    if monotonic()-start > 260:
        print("overall budget reached before",q,m,d,flush=True)
        break
    if run(q,m,d,budget):
        break
```
