```python
from itertools import combinations
from hashlib import sha256
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose3, Minisat22

# Fresh unrestricted-S instance. Unlike directed-edge ranks, A[u,v,h]
# allows the first step from u to land ANYWHERE up to and including v.
start = monotonic()
V = range(28)
fixed = {e for block in (range(7), range(16,21), range(21,28))
         for e in combinations(block, 2)}
E = {e:i for i,e in enumerate((e for e in combinations(V,2) if e not in fixed), 1)}
cnf = []
for a,b,c,d in combinations(V,4):
    es = ((a,b),(b,c),(c,d),(a,d))
    if all(e in E for e in es):
        cnf.append([-E[e] for e in es])
nc = len(cnf)

A = {}
top = len(E)
for span in range(1,28):
    for lo in range(28-span):
        hi = lo+span
        blue = E.get((lo,hi))
        for u,v,step in ((lo,hi,1),(hi,lo,-1)):
            for h in range(1,min(8,span)+1):
                # If v is used, the next path must start at v in the
                # interval ending at u+step. Zero remaining edges is automatic.
                take = [] if blue is None else [blue]
                if h > 1:
                    take.append(-A[v,u+step,h-1])
                if h < 8:
                    top += 1
                    A[u,v,h] = top
                    take.append(top)
                    if h < span:
                        cnf.append([-A[u,v-step,h], top])  # skip v
                cnf.append(take)  # at h=8, forbid this extension

def limited(s, seconds):
    t = Timer(seconds, s.interrupt)
    t.daemon = True
    t.start()
    try:
        return s.solve_limited(expect_interrupt=True)
    finally:
        t.cancel()
        t.join()
        s.clear_interrupt()

print("Free colors, interval flags, cycles, interval clauses:",
      len(E),len(A),nc,len(cnf)-nc,flush=True)
proof = None
with Glucose3(bootstrap_with=cnf, with_proof=True) as s:
    result = limited(s, 75)
    print("Fresh interval encoding, no pair assumptions or path cuts:",
          result, "elapsed", round(monotonic()-start,2),flush=True)
    if result is False:
        proof = s.get_proof()
    elif result is True:
        import numpy as np
        from itertools import islice
        pos = set(x for x in s.get_model() if x>0)
        blue = np.zeros((28,28),dtype=bool)
        for (u,v),x in E.items():
            blue[u,v] = blue[v,u] = x in pos
        print("Blue larger neighbors:",
              [[v for v in range(u+1,28) if blue[u,v]] for u in V],flush=True)
        f = r = c = n9 = n4 = 0
        nine = combinations(V,9)
        while batch := list(islice(nine,32768)):
            z = np.asarray(batch)
            n9 += len(z)
            for i,p in enumerate(((0,8,1,7,2,6,3,5,4),(8,0,7,1,6,2,5,3,4))):
                hits = np.ones(len(z),dtype=bool)
                for j,k in zip(p,p[1:]):
                    hits &= ~blue[z[:,j],z[:,k]]
                if i: r += int(hits.sum())
                else: f += int(hits.sum())
        for a,b,c1,d in combinations(V,4):
            n4 += 1
            c += int(blue[a,b] and blue[b,c1] and blue[c1,d] and blue[a,d])
        print(n9,n4,(f,r,c),flush=True)
        assert (n9,n4,f,r,c) == (6906900,20475,0,0,0)

if proof is not None:
    # Ignore deletions: retaining an already justified clause preserves
    # soundness. Accept an addition only if its negation unit-propagates
    # to conflict, including the final empty clause.
    checked = 0
    empty = False
    with Minisat22(bootstrap_with=cnf) as checker:
        for line in [*proof,"0"]:
            if line.startswith("d"):
                continue
            row = list(map(int,line.split()))
            assert row[-1] == 0
            cl = row[:-1]
            ok,_ = checker.propagate(assumptions=[-x for x in cl])
            assert not ok, ("failed RUP",checked,cl)
            checked += 1
            if not cl:
                empty = True
                break
            checker.add_clause(cl)
    assert empty
    stream = "".join(" ".join(map(str,c))+" 0\n" for c in cnf).encode()
    print("Verified RUP additions through empty clause:", checked,
          "CNF clause-stream SHA256:", sha256(stream).hexdigest(),
          "elapsed", round(monotonic()-start,2),flush=True)
```
