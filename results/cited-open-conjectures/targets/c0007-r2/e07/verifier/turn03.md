```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def formula(n,k):
    E = list(combinations(range(n),2))
    ix = {e:i for i,e in enumerate(E,1)}
    F = [[-ix[e] for e in combinations(T,2)] for T in combinations(range(n),k)]
    F += [[ix[a,f],ix[b,f],ix[b,e],ix[c,e],ix[c,d]]
          for a,b,c,d,e,f in combinations(range(n),6)]
    return E,ix,F

# In a triangle-free red graph every red neighbourhood is blue-complete,
# hence has size <=5. Enumerate the red-minimal 12-vertex possibilities:
# a blocking clause discards just the known colouring and its red supersets.
E,ix,F = formula(12,3)
top=len(E)
for v in range(12):
    cs=CardEnc.atmost([i for e,i in ix.items() if v in e],5,top_id=top,
                      encoding=EncType.seqcounter)
    F.extend(cs.clauses)
    top=cs.nv
t=monotonic()
minimal=[]
with Solver(name='cadical195',bootstrap_with=F) as s:
    while s.solve():
        M={i for i in s.get_model() if 1<=i<=len(E)}
        # Negative K3 clauses persist on deletion; check the AP clauses.
        P=[set(c) for c in F if len(c)==5 and min(c)>0 and max(c)<=len(E)]
        for i in sorted(list(M)):
            if all(len(c&M)>1 for c in P if i in c):
                M.remove(i)
        minimal.append(tuple(sorted(M)))
        s.add_clause([-i for i in M])
        if len(minimal)>=20000 or monotonic()-t>45:
            print("12 enumeration truncated",flush=True)
            break
    else:
        print("12 enumeration exhaustive", flush=True)
print("12 minimal count, red-size histogram, seconds:",
      len(minimal),dict(Counter(map(len,minimal))),round(monotonic()-t,2),flush=True)

# An exact edge-count upper bound for an AP6-free blue graph on n>=5
# is (n-1)+(n-2)+(n-3)+(n-4): strip first blue edge of each column,
# last remaining edge of each row, first of each column, last of each row.
# Any residual edge extends outwards through those four stripped edges.
# On 13 vertices this gives 42; red max degree 5 requires >=46 blue.
# Thus the red neighbourhood of every vertex of a K4/AP6 avoider has <=12 vertices.
# Try the unconditional 19-vertex upper subproblem, with these derived bounds.
E,ix,F=formula(19,4)
top=len(E)
for v in range(19):
    cs=CardEnc.atmost([i for e,i in ix.items() if v in e],12,top_id=top,
                      encoding=EncType.totalizer)
    F.extend(cs.clauses)
    top=cs.nv
with Solver(name='cadical195',bootstrap_with=F) as s:
    s.conf_budget(350000)
    t=monotonic()
    r=s.solve_limited()
    print("19 K4/AP6 status:",r,"seconds",round(monotonic()-t,2),
          s.accum_stats(),flush=True)
    if r is True:
        M=set(s.get_model())
        print("red mask:",hex(sum(1<<(i-1) for i in ix.values() if i in M)))
```
