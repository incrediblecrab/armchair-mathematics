```python
from collections import Counter
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
from math import comb
from pysat.solvers import Glucose4

# Target r=10, where the logged Q bound first fails. Check whether a
# semidegree-one vertex really needs its full charge of four. Reducing
# that charge to two requires just one extra local case beyond the log:
# N0=0, N1=1, N2<=1. Reverse all arcs to give the exceptional root
# outdegree one and relabel its unique outneighbor as vertex 2.
V = range(10)
part = lambda v: v // 2
pairs = [(u,v) for u,v in combinations(V,2) if part(u)!=part(v)]
edge = {p:i+1 for i,p in enumerate(pairs)}
def arc(u,v):
    return edge[u,v] if u<v else -edge[v,u]

clauses = []
nv = len(edge)
def fresh():
    global nv
    nv += 1
    return nv
def add(*xs):
    clauses.append(list(xs))

for v in range(2,10):
    add(arc(0,v) if v==2 else arc(v,0))
exceptions = []
for u in range(1,10):
    e = fresh()
    exceptions.append(e)
    outgoing = [arc(u,v) for v in V if part(u)!=part(v)]
    for sign in (-1,1):
        lits = [sign*x for x in outgoing]
        # At least 2 of 8; at least 3 unless e is true.
        for s in combinations(lits,7):
            add(*s)
        for s in combinations(lits,6):
            add(e,*s)
for i,j in combinations(exceptions,2):
    add(-i,-j)

# Any Hamilton cycle starts 0,2. Forward subset-path implications
# suffice: every actual path forces its corresponding state.
dp = {(1<<2,2):fresh()}
add(dp[1<<2,2])
for mask in range(1<<10):
    if mask&1 or not mask&(1<<2):
        continue
    for v in range(1,10):
        state = dp.get((mask,v))
        if state is None:
            continue
        if mask == 1022:
            if part(v)!=part(0):
                add(-state,-arc(v,0))
            continue
        for w in range(1,10):
            if mask>>w&1 or part(v)==part(w):
                continue
            key = (mask|1<<w,w)
            if key not in dp:
                dp[key] = fresh()
            add(-state,-arc(v,w),dp[key])

def cnf_bytes():
    yield f"p cnf {nv} {len(clauses)}\n".encode()
    for c in clauses:
        yield (" ".join(map(str,c))+" 0\n").encode()
h = sha256()
for line in cnf_bytes():
    h.update(line)
print("Local case N0=0,N1=1,N2<=1; variables, clauses, DIMACS SHA256:",
      nv,len(clauses),h.hexdigest(),flush=True)
with Glucose4(bootstrap_with=clauses,with_proof=True) as solver:
    sat = solver.solve()
    model = solver.get_model() if sat else None
    proof = None if sat else solver.get_proof()
print("SAT" if sat else "UNSAT",flush=True)

if sat:
    pos = set(x for x in model if x>0)
    out = [{v for v in V if part(v)!=part(u) and
            ((abs(arc(u,v)) in pos)==(arc(u,v)>0))} for u in V]
    counts = {(1,0):1}
    for mask in range(1,1024,2):
        for v in V:
            n = counts.get((mask,v),0)
            if not n:
                continue
            for w in out[v]:
                if not mask>>w&1:
                    k = mask|1<<w,w
                    counts[k] = counts.get(k,0)+n
    cycles = sum(counts.get((1023,v),0) for v in V if 0 in out[v])
    semis = Counter(min(len(o),8-len(o)) for o in out)
    assert cycles==0 and semis[0]==0 and semis[1]==1 and semis[2]<=1
    print("Local obstruction only (not regular at r=10). Arc bits in lexicographic",
          "interclass-pair order:", "".join(str(int(edge[p] in pos)) for p in pairs),
          "semidegrees:",sorted(semis.items()),"rooted Hamilton cycles:",cycles)
else:
    # Replay every addition using only unit propagation, not a second
    # search. Keeping deleted clauses is sound because RUP is monotone.
    checked = 0
    empty = False
    h = sha256()
    with Glucose4(bootstrap_with=clauses) as replay:
        for line in proof:
            h.update((line+"\n").encode())
            if line.startswith("d"):
                continue
            ints = list(map(int,line.split()))
            assert ints[-1]==0
            c = ints[:-1]
            consistent,_ = replay.propagate(assumptions=[-x for x in c])
            assert not consistent, ("non-RUP addition",checked,c)
            replay.add_clause(c)
            checked += 1
            empty |= not c
    assert empty
    print("Verified RUP additions:",checked,"empty clause:",empty,
          "proof SHA256:",h.hexdigest(),flush=True)

    def max_score(r):
        best = -1
        winners = []
        for ds in combinations_with_replacement(range(r+1),4):
            if sum(ds)!=2*r:
                continue
            p = [1]
            for d in ds:
                a,b,c = comb(r-d,2),d*(r-d),comb(d,2)
                q = [0]*(len(p)+2)
                for i,x in enumerate(p):
                    q[i] += a*x
                    q[i+1] += b*x
                    q[i+2] += c*x
                p = q
            assert sum(p)==comb(r,2)**4
            score = 4*(p[0]+p[8])+2*(p[1]+p[7])+p[2]+p[6]
            if score>best:
                best,winners = score,[]
            if score==best:
                winners.append(ds)
        return best,winners

    print("r | max refined Q | 4*C(r,2)^4-10*max refined Q | maximizers")
    for r in range(10,38):
        q,ds = max_score(r)
        print(r,q,4*comb(r,2)**4-10*q,ds,sep=" | ")
```
