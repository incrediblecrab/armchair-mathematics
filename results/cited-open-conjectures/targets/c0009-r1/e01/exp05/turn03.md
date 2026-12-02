```python
from itertools import product, combinations
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4

P = 5
start = monotonic()

def audit(n, D):
    def blue(x,y):
        return y-x in D[x%P][y%P]
    bad = []
    for r,s,t in product(range(P), repeat=3):
        sums = {u+v for u in D[r][s] for v in D[s][t] if r+u+v<n}
        bad.append(sums & D[r][t])
    triangles = sum(blue(x,y) and blue(y,z) and blue(x,z)
                    for x,y,z in combinations(range(n),3))
    assert not any(bad) and triangles == 0
    # Fresh finite-vertex DP, without identifying translated intervals.
    low, high = [1]*n, [1]*n
    for w in range(1,n):
        for x in range(n-w):
            y = x+w
            if not blue(x,y):
                u,v = high[y]+1, low[x]+1
                low[x],high[y] = max(low[x],u),max(high[y],v)
    return max(low),max(high),len(bad),sum(map(len,bad)),triangles

def search(n,m,convex,seconds):
    var = 0
    def fresh():
        nonlocal var
        var += 1
        return var
    with Glucose4() as S:
        e = {(r,w): fresh() for r in range(P) for w in range(1,n-r)}
        for (r,u),i in e.items():
            s = (r+u)%P
            for v in range(1,n-r-u):
                S.add_clause([-i,-e[s,v],-e[r,u+v]])
        if convex:
            for r,s in product(range(P), repeat=2):
                vs = [e[r,w] for w in range(1,n-r) if (r+w)%P == s]
                for i,j,k in combinations(vs,3):
                    S.add_clause([-i,j,-k])
        # Each array holds threshold literals for orders 2,...,m.
        # Old high at the right endpoint extends to new low at the left,
        # and vice versa. A present threshold m forbids further extension.
        lo,hi = [[] for _ in range(P)],[[] for _ in range(P)]
        def grow(old,other,blue):
            new = [fresh() for _ in range(min(m-1,max(len(old),len(other)+1)))]
            S.add_clause([blue,new[0]])
            for i,z in enumerate(old):
                S.add_clause([-z,new[i]])
            for i,z in enumerate(other):
                S.add_clause([blue,-z] + ([new[i+1]] if i+1<len(new) else []))
            for u,v in zip(new,new[1:]):
                S.add_clause([u,-v])
            return new
        for w in range(1,n):
            for r in range(min(P,n-w)):
                s = (r+w)%P
                x,y = lo[r],hi[s]
                lo[r],hi[s] = grow(x,y,e[r,w]),grow(y,x,e[r,w])
        timer = Timer(seconds,S.interrupt)
        timer.start()
        try:
            ok = S.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        if ok is not True:
            return ("UNSAT" if ok is False else "timeout"),None,None
        yes = {v for v in S.get_model() if v>0}
        D = [[set() for _ in range(P)] for _ in range(P)]
        for (r,w),v in e.items():
            if v in yes:
                D[r][(r+w)%P].add(w)
        cert = audit(n,D)
        assert max(cert[:2])<=m
        return "SAT",[[sorted(ds) for ds in row] for row in D],cert

# Unrestricted D_rs includes every contiguous-window rule. Start there;
# when it times out, separately test the contiguous subclass.
for a in (7,8,9,10,11,12,13,14,15,16,18,20,24,28,32,36,40):
    n = 5*(a-1)//2
    if monotonic()-start>257:
        break
    sec = 7 if a<=12 else 5
    status,D,cert = search(n,a-1,False,sec)
    print("a,N",a,n,"unrestricted cap",a-1,status,flush=True)
    if status=="SAT":
        print("COUNTEREXAMPLE D",D,"audit (low max,high max,triples,intersection size,triangles)",cert,flush=True)
        break
    if status=="timeout":
        status2,D,cert = search(n,a-1,True,sec)
        print("  contiguous cap",a-1,status2,flush=True)
        if status2=="SAT":
            print("COUNTEREXAMPLE D",D,"audit",cert,flush=True)
            break
    if a in (7,8,9,10,11,12,14,16,20,24,32,40):
        status2,D,cert = search(n,a,False,4)
        print("  unrestricted cap",a,status2,"audit",cert,flush=True)
        if status2=="SAT" and a in (9,12,16,24,40):
            print("  near-threshold D",D,flush=True)
    print("  elapsed",round(monotonic()-start,1),flush=True)
```
