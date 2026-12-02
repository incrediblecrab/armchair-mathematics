```python
from itertools import combinations
from collections import defaultdict
from hashlib import sha256
from pysat.solvers import Glucose3, Minisat22

# Test the same matching family over ALL order-preserving interleavings.
# First use just paths that change sides exactly once.
pairs = [(i, 16-j) for i, j in enumerate((1,3,2,4,7,6,5), 1)]
loc = {v:(i,t) for i,P in enumerate(pairs+[(8,)]) for t,v in enumerate(P)}
def traversal(V, low=True):
    a, b = 0, len(V)-1
    out = []
    while a <= b:
        if low:
            out.append(V[a]); a += 1
        else:
            out.append(V[b]); b -= 1
        low = not low
    return tuple(out)
def internal_blue(P):
    return all(loc[a][0] != loc[b][0] for a,b in zip(P,P[1:]))
def crossred(side, a, b):
    if side:
        a,b = b,a
    (i,t),(j,w) = loc[a],loc[b]
    if i == j == 7:
        return None  # fixed red
    z = 8*i+j+1
    return z if t != w else -z
def before(side,a,b):
    # A_a < B_b if side=0; B_a < A_b if side=1.
    return 64+15*(a-1)+b-1 if not side else -(64+15*(b-1)+a-1)

order_cnf = []
for i in range(1,16):
    for j in range(1,16):
        z = before(0,i,j)
        if i < 15: order_cnf.append([-before(0,i+1,j), z])
        if j < 15: order_cnf.append([-z, before(0,i,j+1)])

records = {}
for t in range(1,13):
    # Outer t vertices are from one side; the remaining 13-t are
    # inside the gap (L,R), all from the opposite side.
    outer, inner = {}, {}
    for V in combinations(range(1,16), t):
        P = traversal(V)
        if internal_blue(P):
            nl = (t+1)//2
            outer.setdefault((V[nl-1], V[nl] if nl<t else 16, P[-1]), P)
    for V in combinations(range(1,16), 13-t):
        Q = traversal(V, low=(t%2==0))
        if internal_blue(Q):
            inner.setdefault((V[0],V[-1],Q[0]), Q)
    for side in (0,1):
        for (L,R,a),P in outer.items():
            for (u,v,b),Q in inner.items():
                z = crossred(side,a,b)
                if z is None: continue
                c = [z,-before(side,L,u)]
                if R != 16: c.append(-before(1-side,v,R))
                c = tuple([z]+sorted(c[1:]))
                if c not in records: records[c] = (side,P,Q)

bybit = defaultdict(list)
for c in sorted(records):
    bybit[abs(c[0])].append(c)
print("order clauses, distinct one-crossing clauses:", len(order_cnf), len(records), flush=True)

with Glucose3(bootstrap_with=order_cnf) as S:
    for z,cs in bybit.items():
        for c in cs: S.add_clause([-(288+z), *c])
    active = [288+z for z in sorted(bybit)]
    sat = S.solve(assumptions=active)
    if sat:
        model = {z for z in S.get_model() if z>0}
    else:
        active = sorted(S.get_core())
        for s in active[:]:
            test = [v for v in active if v != s]
            if not S.solve(assumptions=test): active=test

if not sat:
    used = [s-288 for s in active]
    F = order_cnf + [list(c) for z in used for c in bybit[z]]
    print("ALL shuffles UNSAT using one-crossing paths; sufficient bit groups:", used, flush=True)
    with Glucose3(bootstrap_with=F, with_proof=True) as S:
        assert not S.solve()
        proof = S.get_proof()
    added = 0
    with Minisat22(bootstrap_with=F) as U:
        for line in proof:
            if line.startswith("d"): continue
            c = list(map(int,line.split()))
            assert c.pop() == 0
            ok,_ = U.propagate(assumptions=[-x for x in c])
            assert not ok, ("non-RUP addition",c)
            U.add_clause(c)
            added += 1
        assert not U.propagate()[0]
    print("unguarded clauses, checked RUP additions, proof SHA256:",
          len(F), added, sha256(("\n".join(proof)+"\n").encode()).hexdigest())
else:
    order = [None]*30
    for i in range(1,16):
        order[i-1+sum(before(0,i,j) not in model for j in range(1,16))] = (0,i)
    for j in range(1,16):
        order[j-1+sum(before(0,i,j) in model for i in range(1,16))] = (1,j)
    assert len(set(order))==30 and None not in order
    def red(x,y):
        (h,a),(k,b) = x,y
        if h==k: return loc[a][0]==loc[b][0]
        z = crossred(h,a,b)
        return z is None or ((z>0)==(abs(z) in model))
    rr = [[red(x,y) for y in order] for x in order]
    tri = sum(rr[a][b] and rr[b][c] and rr[a][c] for a,b,c in combinations(range(30),3))
    total = 0
    for p in range(6,24):
        prev = [[0]*30+[1] for _ in range(p+1)]
        for _ in range(6):
            nxt = [[0]*31 for _ in range(p+1)]
            for h in range(p+1,30):
                acc = 0
                for a in range(p+1):
                    if not rr[a][h]:
                        nxt[a][h] = acc
                        acc += sum(prev[a][h+1:])
            prev = nxt
        total += sum(prev[p])
    print("survives one-crossing constraints; shuffle:", "".join("AB"[h] for h,_ in order))
    print("bits:", "".join(str(int(z in model)) for z in range(1,64)))
    print("red triangles, blue ordered AP13:", tri,total)
```
