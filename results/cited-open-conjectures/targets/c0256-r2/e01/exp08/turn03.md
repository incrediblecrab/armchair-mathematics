```python
from functools import lru_cache
from itertools import combinations_with_replacement
from math import gcd
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Minisat22

@lru_cache(None)
def upper(n):
    return 0 if n == 1 else max(5*n//8, (n-1)//3 + upper(n//2))

def edge(n,x,y,z):
    return tuple(sorted({x,y,z,(x+y)%n,(x+z)%n,(y+z)%n,(x+y+z)%n}))

@lru_cache(None)
def initial_edges(n):
    es = {edge(n,x,x,z) for x in range(1,n) for z in range(1,n)}
    es.update(edge(n,x,y,z) for x,y,z in
              combinations_with_replacement(range(n//32,n,n//32),3))
    return [[-1-v for v in e] for e in sorted(es,key=lambda e:(len(e),e)) if 0 not in e]

def bad_edges(n,A,limit):
    b = sum(1<<x for x in A)
    mask = (1<<n)-1
    sh = [((b>>i)|(b<<(n-i))) & mask for i in range(n)]
    found = set()
    for x,y in combinations_with_replacement(sorted(A),2):
        p = (x+y)%n
        if p not in A:
            continue
        zs = b & sh[x] & sh[y] & sh[p] & (-1<<y)
        while zs:
            bit = zs & -zs
            found.add(edge(n,x,y,bit.bit_length()-1))
            if len(found)==limit:
                return found
            zs -= bit
    return found

solved = set()
def run(q,m,seconds):
    n = q*m
    k = 5*n//8+1
    half_bound = upper(n//2)
    # The even subgroup has q/2 windows modulo m. Refining a fiber by a
    # power of two preserves the window form: restrict d*t to one residue
    # class and divide that progression and its interval by the same factor.
    if any(n0==n//2 and q0%(q//2)==0 for q0,n0 in solved):
        half_bound = 5*(n//2)//8
    cases = list(range(k-half_bound,(n-1)//3+1))
    units = list(range(1,m//2,2))
    pool = IDPool(start_from=n+1)
    cnf = [[-1]]
    def atmost(vs,b):
        if b<len(vs):
            cnf.extend(CardEnc.atmost(vs,b,vpool=pool,encoding=EncType.seqcounter).clauses)
    # A common unit dilation normalizes d_0 to 1; reversal negates a
    # slope without changing its collection of windows.
    for r in range(q):
        ds = [1] if r==0 else units
        sel = [pool.id() for _ in ds]
        cnf.append(sel)
        for u,d in zip(sel,ds):
            order = [1+r+q*(pow(d,-1,m)*j%m) for j in range(m)]
            starts = [pool.id() for _ in order]
            for j,v in enumerate(order):
                cnf.append([-u,order[j-1],-v,starts[j]])
            atmost(starts,1)
            if r==1:
                step = m//gcd(q,m)
                cnf.extend([[-j] for j in starts[step:]])
    # Summing the forbidden triples (x,2x,3x) over odd x gives
    # |A intersect odds| + |A intersect (2 mod 4)| <= n/2.
    h4 = [1+x for x in range(0,n,4)]
    atmost([-v for v in h4],len(h4)-(k-n//2))
    atmost(h4,upper(n//4))
    # If x,2x are in A and x is even, each orbit of +x on the odds
    # avoids three consecutive selected positions.
    guards = {}
    for o in cases:
        g = pool.id()
        guards[o] = g
        for x in range(2,n,2):
            h = n//gcd(x,n)
            if n//(2*h)*(2*h//3) < o:
                cnf.append([-g,-1-x,-1-(2*x%n)])
    top = pool.top
    rhs = {}
    for p in (0,1):
        vs = [-1-x for x in range(p,n,2)]
        with ITotalizer(lits=vs,ubound=n//2,top_id=top) as t:
            cnf.extend(t.cnf.clauses)
            rhs[p] = list(t.rhs)
            top = t.top_id
    ts = monotonic()
    done = []
    rounds = extra = 0
    with Minisat22(bootstrap_with=initial_edges(n)+cnf) as s:
        timer = Timer(seconds,s.interrupt)
        timer.daemon = True
        timer.start()
        try:
            for o in cases:
                ass = [guards[o],-rhs[1][n//2-o],-rhs[0][n//2-(k-o)]]
                while monotonic()-ts < seconds:
                    ans = s.solve_limited(assumptions=ass,expect_interrupt=True)
                    if ans is False:
                        done.append(o)
                        break
                    if ans is None:
                        break
                    rounds += 1
                    A = {v-1 for v in s.get_model() if 1<=v<=n}
                    bad = bad_edges(n,A,2000)
                    if not bad:
                        pars = []
                        for r in range(q):
                            for d in units:
                                J = {d*t%m for t in range(m) if r+q*t in A}
                                a = next((j for j in J if (j-1)%m not in J),0)
                                if J == {(a+j)%m for j in range(len(J))}:
                                    pars.append((d,a,len(J)))
                                    break
                        count = sum(all(v%n in A for v in (x+y,x+z,y+z,x+y+z))
                                    for x in A for y in A for z in A)
                        assert len(pars)==q and len(A)>=k and count==0
                        print("COUNTEREXAMPLE q M size ordered_count parameters",
                              q,m,len(A),count,pars,flush=True)
                        return True
                    extra += len(bad)
                    for e in sorted(bad):
                        s.add_clause([-1-v for v in e])
                if o not in done:
                    break
        finally:
            timer.cancel()
            timer.join()
    if done==cases:
        solved.add((q,n))
    print("INDEPENDENT q M N target",q,m,n,k,"half_bound",half_bound,
          "UNSAT",done,"unresolved",sorted(set(cases)-set(done)),
          "models extra_edges seconds",rounds,extra,round(monotonic()-ts,2),flush=True)
    return False

for q,m,sec in [(8,8,7),(16,4,7),(8,16,30),(16,8,45),(8,32,70),(16,16,95)]:
    if run(q,m,sec):
        break
```
