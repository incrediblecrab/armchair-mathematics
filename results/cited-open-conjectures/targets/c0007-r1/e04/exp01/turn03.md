```python
from itertools import combinations as C, permutations
from collections import Counter
from functools import lru_cache
from threading import Timer
from time import monotonic
from pysat.solvers import Solver

begin = monotonic()

def limited(s, sec):
    timer = Timer(sec, s.interrupt)
    timer.daemon = True
    timer.start()
    try:
        return s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()

def check(F, proof, sec):
    deadline = monotonic() + sec
    steps = 0
    with Solver(name='m22', bootstrap_with=F) as s:
        for line in [*proof, '0']:
            if line.startswith('d'):
                continue
            if steps % 128 == 0 and monotonic() > deadline:
                return None
            row = list(map(int, line.split()))
            assert row[-1] == 0
            c = row[:-1]
            if s.propagate(assumptions=[-x for x in c])[0]:
                return None
            steps += 1
            if not c:
                return steps
            s.add_clause(c)
    return None

# At p=19 the 18-vertex prefix has exactly four AP4 starts:
# at most four by Q, at least four by the checked 14-nonstart bound.
# Write them s1<s2<s3<s4; label Q by their partners, NOT by vertex order.
# Each gate qi has first blue neighbour si. Before sj the 5-j unused gates
# are red-complete to the entire prefix and to the j-1 used gates.
# Consequently the retained prefix + used gates avoids even a red Kj.
# Before s1 there is no available gate, so s1=1.
@lru_cache(maxsize=5)
def template(j, m):
    h = j-1
    P = tuple(range(1,m+1))
    G = tuple(range(m+1,m+h+1))
    V = P+G
    E = {ij:i for i,ij in enumerate(C(V,2),1)}
    top = len(E)
    O = {}
    for g,t in C(G,2):
        top += 1
        O[g,t], O[t,g] = top,-top
    F = [[-E[ij] for ij in C(X,2)] for X in C(V,j)]
    F.extend([E[ij]] for ij in C(G,2))
    for g,t,u in permutations(G,3):
        F.append([-O[g,t],-O[t,u],O[g,u]])
    # All original AP6 clauses on the retained vertices, conditional on
    # actual gate order. Four or more gates would require a blue gate edge.
    for r in range(min(3,h)+1):
        for order in permutations(G,r):
            guard = [-O[u,v] for u,v in zip(order,order[1:])]
            for X in C(P,6-r):
                a,b,c,d,e,f = X+order
                F.append(guard+[E[a,f],E[b,f],E[b,e],E[c,e],E[c,d]])
    return P,G,E,F

def probe(j,m,A,sec):
    P,G,E,base = template(j,m)
    F = base.copy()
    for b,g in zip(A,G):
        F.append([-E[b,g]])
        F.extend([E[a,g]] for a in range(1,b))
        F.extend([E[b,t]] for t in G if t!=g)
    F.extend([E[a,d],E[b,d],E[b,c]] for a,b,c,d in C(P,4) if a not in A)
    with Solver(name='g4', bootstrap_with=F, with_proof=True) as s:
        ans = limited(s,sec)
        if ans is True:
            return 'sat',0
        if ans is None:
            return '?',0
        k = check(F,s.get_proof(),max(3,sec))
        return ('excluded',k) if k is not None else ('unchecked',0)

profiles = [(1,)]
stats = Counter()
for j,upper in [(2,4),(3,9),(4,13)]:
    # Nonstarts before sj avoid blue AP4 and red Kj, hence number
    # at most 3,7,10 respectively. The other j-1 vertices are starts.
    nxt = []
    summary = []
    for A in profiles:
        m = upper
        while m >= A[-1]:
            if monotonic()-begin > 185:
                status,k = '?',0
            else:
                status,k = probe(j,m,A,2)
            stats[status] += 1
            stats['RUP additions'] += k
            if status != 'excluded':
                break
            m -= 1
        summary.append((A,m,status))
        # Deleting a final segment preserves the relaxation, so a checked
        # exclusion at m+1 applies to every longer retained prefix too.
        nxt.extend(A+(b,) for b in range(A[-1]+1,m+2))
    print("before start",j,"(earlier starts, upper length, boundary status):",
          summary,flush=True)
    profiles = nxt

print("p=19 four-start profiles still possible after projections:",len(profiles),
      "of",sum(1 for _ in C(range(2,16),3)),
      "projection statistics",dict(stats),flush=True)

# Keep all 18 prefix vertices and all four red gates. A checked exclusion
# here applies to every one of the 20 placements of Q, in every gate order.
# SAT is only a projection on 22 vertices.
result = Counter()
excluded = []
sat = []
for A in sorted(profiles,key=lambda z:(-z[3],-z[2],-z[1])):
    if monotonic()-begin > 265:
        break
    status,k = probe(5,18,A,1.5)
    result[status] += 1
    if status=='excluded':
        excluded.append((A,k))
    elif status=='sat':
        sat.append(A)
print("18-prefix + four gates:",dict(result),"checked exclusions:",excluded,
      "SAT sample:",sat[:8],"untested:",len(profiles)-sum(result.values()),flush=True)
```
