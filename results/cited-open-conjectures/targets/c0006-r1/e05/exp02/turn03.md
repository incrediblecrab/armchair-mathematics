```python
from itertools import combinations
from functools import lru_cache
from hashlib import sha256
from time import monotonic
from pysat.solvers import Glucose3, Minisat22

# A positive vertex is A_i, a negative vertex B_i. Patterns are in traversal order.
start = monotonic()
pairs = [(i, 16-j) for i,j in enumerate((1,3,2,4,7,6,5), 1)]
loc = {v:(i,t) for i,P in enumerate(pairs+[(8,)]) for t,v in enumerate(P)}
line = (0,2,4,6,8,10,12,11,9,7,5,3,1)  # traversal indices in increasing vertex order
walk = tuple(line.index(i) for i in range(13))
def before(x,y):
    if x < 0:
        return -before(y,x)
    return 64+15*(x-1)+(-y-1)
def red(x,y):
    if x*y > 0:
        return 999 if loc[abs(x)][0] == loc[abs(y)][0] else 0
    if x < 0:
        x,y = y,x
    (i,t),(j,u) = loc[x],loc[-y]
    if i == j == 7:
        return 999
    z = 8*i+j+1
    return z if t != u else -z

order_cnf = []
for i in range(1,16):
    for j in range(1,16):
        z = before(i,-j)
        if i < 15: order_cnf.append([-before(i+1,-j),z])
        if j < 15: order_cnf.append([-z,before(i,-j-1)])

def mixed(pat,seq):
    return [(u,v) for u,v in zip(seq,seq[1:]) if pat[u] != pat[v]]

records, seen = {},set()
solver = Minisat22(bootstrap_with=order_cnf)

def add_pattern(pat):
    if pat in seen:
        return
    seen.add(pat)
    changes = mixed(pat,range(13))
    guards = mixed(pat,line)
    exposed = {i for uv in changes+guards for i in uv}
    tables = []
    for side in (0,1):
        ids = [i for i in line if pat[i] == side]
        boundary = sorted(exposed.intersection(ids))
        internal = [i for i in range(12) if pat[i] == pat[i+1] == side]
        reps = {}
        for V in combinations(range(1,16),len(ids)):
            p = [0]*13
            for i,v in zip(ids,V):
                p[i] = -v if side else v
            if any(red(p[i],p[i+1]) for i in internal):
                continue
            reps.setdefault(tuple(p[i] for i in boundary),tuple(p))
        tables.append(reps.values())
    for A in tables[0]:
        for B in tables[1]:
            P = tuple(map(int.__add__, A, B))
            R = {red(P[i],P[j]) for i,j in changes}
            if 999 in R or any(-z in R for z in R):
                continue
            clause = tuple(sorted(R | {-before(P[i],P[j]) for i,j in guards}))
            if clause not in records:
                records[clause] = P
                solver.add_clause(clause)

def unit_conflict(F, assumptions):
    truth = set(assumptions)
    if any(-z in truth for z in truth):
        return True
    while True:
        n = len(truth)
        for c in F:
            if any(z in truth for z in c):
                continue
            open_lits = [z for z in c if -z not in truth]
            if not open_lits:
                return True
            if len(open_lits) == 1:
                truth.add(open_lits[0])
        if len(truth) == n:
            return False

def verify_unsat():
    clauses = list(records)
    with Glucose3(bootstrap_with=order_cnf) as S:
        for i,c in enumerate(clauses,289):
            S.add_clause([-i,*c])
        sel = list(range(289,289+len(clauses)))
        assert not S.solve(assumptions=sel)
        sel = sorted(S.get_core())
        block = len(sel)//2
        while block:
            for a in range(0,len(sel),block)[::-1]:
                test = sel[:a]+sel[a+block:]
                if not S.solve(assumptions=test):
                    sel = test
            block //= 2
        core = [clauses[i-289] for i in sel]

    # Reconstruct each core clause independently from the increasing 13-tuple.
    masks = []
    for c in core:
        P = records[c]
        V = [P[i] for i in line]
        assert [x for x in V if x>0] == sorted(x for x in V if x>0)
        assert [-x for x in V if x<0] == sorted(-x for x in V if x<0)
        T = [V[i] for i in (0,12,1,11,2,10,3,9,4,8,5,7,6)]
        R = {red(x,y) for x,y in zip(T,T[1:])} - {0}
        G = {-before(x,y) for x,y in zip(V,V[1:]) if x*y<0}
        assert 999 not in R and set(c) == R | G
        masks.append("%04x:%04x:%04x" % (sum(1<<(x-1) for x in V if x>0),
                   sum(1<<(-x-1) for x in V if x<0), sum(1<<k for k,x in enumerate(V) if x<0)))

    F = [tuple(c) for c in order_cnf]+core
    with Glucose3(bootstrap_with=F, with_proof=True) as S:
        assert not S.solve()
        proof = S.get_proof()
    added = []
    for text in proof + ["0"]:
        if text.startswith("d"):
            continue
        row = list(map(int,text.split()))
        assert row.pop() == 0
        assert unit_conflict(F,[-v for v in row]), ("bad RUP",row)
        F.append(tuple(row))
        added.append(" ".join(map(str,row+[0])))
        if not row:
            break
    print("ALL interleavings excluded; core paths, distinct cross bits, checked RUP lines:",
          len(core),len({abs(z) for c in core for z in c if abs(z)<64}),len(added))
    print("RUP sha256:",sha256(("\n".join(added)+"\n").encode()).hexdigest())
    print("certificate masks (A labels:B labels:B ranks; bit 0 means label/rank 1):")
    print(" ".join(masks),flush=True)

def inspect_model():
    assert solver.solve()
    bits = {z for z in solver.get_model() if z>0}
    order = [0]*30
    for i in range(1,16):
        order[i-1+sum(before(i,-j) not in bits for j in range(1,16))] = i
    for j in range(1,16):
        order[j-1+sum(before(i,-j) in bits for i in range(1,16))] = -j
    assert len(set(order))==30 and 0 not in order
    def isred(i,j):
        z = red(order[i],order[j])
        return z==999 or (z!=0 and ((z>0)==(abs(z) in bits)))
    @lru_cache(None)
    def count(i,j,n,low):
        if isred(i,j): return 0
        if n==2: return 1
        if low: return sum(count(k,j,n-1,False) for k in range(i+1,j-n+3))
        return sum(count(i,k,n-1,True) for k in range(i+n-2,j))
    print("surviving restricted model:", "".join("A" if x>0 else "B" for x in order),
          "".join(str(int(z in bits)) for z in range(1,64)))
    print("red triangles, blue ordered AP13:",
          sum(all(isred(x,y) for x,y in combinations(V,2)) for V in combinations(range(30),3)),
          sum(count(i,j,13,True) for i,j in combinations(range(30),2) if j-i>=12), flush=True)

def pattern(indices):
    return tuple(int(i in indices) for i in range(13))
stages = [
    ("one minority vertex", [pattern({i}) for i in range(13)]),
    ("one side change", [pattern(range(t)) for t in range(1,13)]),
]
for m in range(2,7):
    pats = [pattern(range(j,j+m)) for j in range(14-m)]
    pats += [pattern(tuple(range(j))+tuple(range(13-(m-j),13))) for j in range(1,m)]
    stages.append((f"two side changes, minority size {m}",pats))
for label,pats in stages:
    for pat in pats:
        add_pattern(pat)
        add_pattern(tuple(1-x for x in pat))
        if not solver.solve():
            break
        if monotonic()-start > 170 or len(records)>350000:
            break
    sat = solver.solve()
    print(label, "cumulative patterns/clauses:",len(seen),len(records),
          "SAT" if sat else "UNSAT", flush=True)
    if not sat:
        verify_unsat()
        break
    if monotonic()-start > 170 or len(records)>350000:
        inspect_model()
        break
else:
    inspect_model()
solver.delete()
```
