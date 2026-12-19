```python
from itertools import combinations, product
from threading import Timer
from collections import Counter
from pysat.solvers import Glucose4

def path(*v):
    return list(zip(v,v[1:]))

def cycle(n):
    return [(v,(v+1)%n) for v in range(n)]

P = cycle(5) + path(4,5,6,0) + path(6,7,8,1) + path(8,9,10,2)
ports = (3,5,7,9,10)
C = cycle(16) + [(2,14),(3,12),(5,11),(7,10),(8,15),(9,13)]
ads = [(a,d) for d in (1,-1) for a in range(5)]

# Does the C16 family attain the pentagon lower bound, even with both poles?
# Keep the already certified 8:3 result independent of this stronger test.
def solve(north,south,limit):
    E = [(16*i+u,16*i+v) for i in range(5) for u,v in C]
    E += [(16*i+4,16*((i+1)%5)) for i in range(5)]
    n = 80
    for side,alignments in [(1,north),(6,south)]:
        for a,d in alignments:
            E.extend((n+u,n+v) for u,v in P)
            E.extend((16*i+side,n+ports[(a+d*i)%5]) for i in range(5))
            n += 11
    def var(v,c):
        return 5*v+c+1
    with Glucose4() as S:
        for v in range(n):
            xs = [var(v,c) for c in range(5)]
            for q in combinations(xs,4):
                S.add_clause(q)
            for q in combinations(xs,3):
                S.add_clause([-x for x in q])
        for u,v in E:
            for c in range(5):
                S.add_clause([-var(u,c),-var(v,c)])
        # Every 5:2 coloring of a pentagon is this one up to color permutation:
        # each color covers a nonadjacent pair, and each such pair occurs once.
        for i,v in enumerate((0,1,2,14,15)):
            for c in (i,(i+2)%5):
                S.add_clause([var(v,c)])
        t = Timer(limit,S.interrupt)
        t.start()
        try:
            ok = S.solve_limited(expect_interrupt=True)
        finally:
            t.cancel()
            t.join()
        if ok is not True:
            return ("timeout" if ok is None else "UNSAT"),None
        positive = set(S.get_model())
    m = bytes(sum(1<<c for c in range(5) if var(v,c) in positive) for v in range(n))
    assert all(x.bit_count()==2 for x in m)
    assert all(not(m[u]&m[v]) for u,v in E)
    return "5:2 certified",m

status,m = solve(ads,ads,20)
print("C16, common equator for 100 alignments:",status,flush=True)
if m is not None:
    print("equator:",[m[j:j+16].hex() for j in range(0,80,16)])
    print("poles (north then south in ads order):",
          [m[j:j+11].hex() for j in range(80,len(m),11)])
else:
    # Site rotation removes the north offset; retain both signs independently.
    hist = Counter()
    for dn in (1,-1):
        for south in ads:
            north = (0,dn)
            status,m = solve([north],[south],4)
            hist[status] += 1
            print(north,south,status,
                  m.hex() if m is not None and hist[status]==1 else "",flush=True)
    print("C16 counts among 100 labeled choices:",{s:5*c for s,c in hist.items()})
```
