```python
from itertools import combinations_with_replacement
from threading import Timer
from time import monotonic
from math import gcd
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool

# F_q(M) = maximum with one canonical interval per residue mod q.
# The even section of F_24(2M), after division by 2, belongs to F_12(M)
# exactly, not merely F_24(M). Test whether this alone rules out a win.
start = monotonic()
deadline = start + 267
bounds = {}
previous = {2:1, 4:2, 8:5, 16:10, 32:20, 64:40, 128:80}

def cube(M,x,y,z):
    return tuple(sorted({x,y,z,(x+y)%M,(x+z)%M,(y+z)%M,(x+y+z)%M}))

def endpoints(M,q,A):
    out = []
    for r in range(q):
        t = [j for j,a in enumerate(range(r,M,q)) if a in A]
        assert not t or t == list(range(t[0],t[-1]+1))
        out.append((t[0],t[-1]+1) if t else (0,0))
    return out

def cuts(M,A,limit):
    # For each x,y in A with x+y in A, intersect the four necessary
    # translates for z. Include repetitions; an empty result is exact.
    mask = sum(1<<a for a in A)
    full = (1<<M)-1
    shift = [((mask>>i)|(mask<<(M-i))) & full for i in range(M)]
    out = set()
    for x in sorted(A):
        for y in range(x,M):
            s = (x+y)%M
            if y not in A or s not in A:
                continue
            W = mask & shift[x] & shift[y] & shift[s] & (-(1<<y))
            if W:
                for z in ((W & -W).bit_length()-1, W.bit_length()-1):
                    out.add(cube(M,x,y,z))
                if len(out) >= limit:
                    return out
    return out

def run(M,q,seconds):
    end = min(deadline, monotonic()+seconds)
    pool = IDPool(start_from=M+1)
    seeds = [set(range(1,M,2))] if q%2==0 else []
    seeds += [set(range(M//4+1,3*M//4)),set()]
    A0 = max((a for a in seeds if not cuts(M,a,1)),key=len)
    lo = len(A0)
    hi = previous.get(M,2*M//3)  # all q tested divide 24
    seen = set()
    with Solver(name='cadical195') as S:
        S.add_clause([-1])
        for r in range(q):
            row = [a+1 for a in range(r,M,q)]
            if len(row)<3:
                continue
            pre = row[0]
            for j in range(1,len(row)-1):
                S.add_clause([-pre,row[j],-row[j+1]])
                nxt = pool.id()
                S.add_clause([-pre,nxt])
                S.add_clause([-row[j],nxt])
                S.add_clause([-nxt,pre,row[j]])
                pre = nxt
        d = 2
        while d<=M//2:
            subq = q//gcd(q,d)
            m = M//d
            ub = bounds.get((m,subq),(0,previous.get(m,2*m//3)))[1]
            vs = [a+1 for a in range(0,M,d)]
            S.append_formula(CardEnc.atmost(vs,bound=ub,vpool=pool,
                                            encoding=EncType.totalizer).clauses)
            d *= 2
        def add(f):
            if 0 not in f and f not in seen:
                S.add_clause([-a-1 for a in f])
                seen.add(f)
        for x in range(1,M):
            for y in range(1,M):
                add(cube(M,x,x,y))
        if M<=48:
            for t in combinations_with_replacement(range(1,M),3):
                add(cube(M,*t))
        need = 5*(2*M)//8+1-(2*M-1)//3
        first = True
        with ITotalizer(lits=list(range(-1,-M-1,-1)),ubound=M-lo,
                        top_id=pool.top) as card:
            S.append_formula(card.cnf.clauses)
            while lo<hi and monotonic()<end:
                k = need if first and q==12 and lo<need<=hi else (lo+hi+1)//2
                first = False
                while monotonic()<end:
                    timer = Timer(max(.01,end-monotonic()),S.interrupt)
                    timer.daemon = True
                    timer.start()
                    try:
                        ans = S.solve_limited(assumptions=[-card.rhs[M-k]],
                                              expect_interrupt=True)
                    finally:
                        timer.cancel()
                        timer.join()
                    if ans is not True:
                        if ans is False:
                            hi=k-1
                        break
                    A = {v-1 for v in S.get_model() if 1<=v<=M}
                    assert len(A)>=k
                    E = cuts(M,A,2500)
                    if not E:
                        endpoints(M,q,A)
                        A0,lo = A,len(A)
                        break
                    for f in E:
                        add(f)
                if monotonic()>=end:
                    break
    assert lo<=hi
    bounds[M,q] = lo,hi
    print("M,q",M,q,"certified range",lo,hi,
          "edges",len(seen),"elapsed",round(monotonic()-start,1),flush=True)
    if q==12:
        print("parent N",2*M,"even section needed",need,
              "EXCLUDED" if hi<need else "not excluded by this bound",
              "best checked section endpoints",endpoints(M,q,A0),flush=True)

for M in (16,32,64,128,256,512):
    for q,sec in ((3,7),(6,11),(12,42)):
        if monotonic()+2<deadline:
            run(M,q,sec)
print("bounds",bounds,flush=True)
```
