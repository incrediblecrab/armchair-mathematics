```python
from itertools import combinations, islice
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from pysat.solvers import Glucose4

V = range(28)
block = [0]*7 + [1]*9 + [2]*5 + [3]*7
pairs = list(combinations(V, 2))
cross = [e for e in pairs if block[e[0]] != block[e[1]]]
X = {e: k for k, e in enumerate(cross, 1)}
assert len(X) == 290

def edge(i, j):
    return (i, j) if i < j else (j, i)

def cycle(t):
    a,b,c,d = t
    return ((a,b),(b,c),(c,d),(a,d))

def longest(blue):
    @lru_cache(None)
    def directed(i,j):
        a,b = edge(i,j)
        if (a,b) in blue:
            return ()
        tail = max(((j,), *(directed(j,k) for k in range(a+1,b))), key=len)
        return (i,) + tail
    return directed

def certify(blue):
    import numpy as np
    B = np.zeros((28,28), dtype=bool)
    for i,j in blue:
        B[i,j] = B[j,i] = True
    counts, denominators = [0,0,0], []
    for n in (9,4):
        it = combinations(V,n)
        checked = 0
        while batch := list(islice(it,32768)):
            s = np.array(batch, dtype=np.int16)
            checked += len(s)
            orders = ((0,8,1,7,2,6,3,5,4),(8,0,7,1,6,2,5,3,4)) if n == 9 else ((0,1,2,3,0),)
            for h,p in enumerate(orders):
                keep = np.ones(len(s),dtype=bool)
                for u,v in zip(p,p[1:]):
                    value = B[s[:,u],s[:,v]]
                    keep &= ~value if n == 9 else value
                counts[h if n == 9 else 2] += int(keep.sum())
        denominators.append(checked)
    print("numeric labels 0..27, larger blue neighbors:",
          [[v for v in range(u+1,28) if B[u,v]] for u in V])
    print("denominators",denominators,"F,R,C",counts,flush=True)
    assert denominators == [6906900,20475] and counts == [0,0,0]

def experiment(partner):
    fixed = {(7,9),partner}
    print("\nNumeric internal blue edges:", sorted(fixed), flush=True)
    neg = set()
    for t in combinations(V,4):
        es = cycle(t)
        if all(e in X or e in fixed for e in es):
            neg.add(tuple(sorted(-X[e] for e in es if e in X)))

    # Once a nested red path uses an intrablock edge its entire suffix
    # stays in that block. Record exact paper clauses for short crossing prefixes.
    cap = 3
    inside = longest(fixed)
    positives = set()
    def extend(i,j,need,prefix):
        a,b = edge(i,j)
        if b-a+1 < need:
            return
        if block[a] == block[b]:
            if len(inside(i,j)) >= need:
                positives.add(tuple(sorted(prefix)))
            return
        if len(prefix) == cap:
            return
        new = prefix + (X[a,b],)
        if need == 2:
            positives.add(tuple(sorted(new)))
        else:
            for k in range(a+1,b):
                extend(j,k,need-1,new)
    for i,j in pairs:
        extend(i,j,9,())
        extend(j,i,9,())
    def minimal(family):
        return sorted((c for c in family
                       if not any(s in family for k in range(len(c)) for s in combinations(c,k))),
                      key=lambda c:(len(c),c))
    neg = minimal(neg)
    pos = minimal(positives)
    print("non-subsumed cycle/path clauses by length:",
          sorted(Counter(map(len,neg)).items()), sorted(Counter(map(len,pos)).items()),flush=True)

    def complete_dp():
        true = len(X)+1
        dp = {}
        clauses = [(true,)]
        def v(side,i,j,k):
            if k <= 1:
                return true
            if j-i+1 < k or k == 9:
                return -true
            key = side,i,j,k
            if key not in dp:
                dp[key] = true + len(dp)+1
            return dp[key]
        def add(*c):
            if true not in c:
                clauses.append(tuple(x for x in c if x != -true))
        for i,j in pairs:
            B = X.get((i,j), true if (i,j) in fixed else -true)
            for k in range(2,min(9,j-i+1)+1):
                l,r = v(0,i,j,k),v(1,i,j,k)
                add(-v(0,i,j-1,k),l)
                add(-v(1,i+1,j,k),r)
                add(B,-v(1,i+1,j,k-1),l)
                add(B,-v(0,i,j-1,k-1),r)
        return clauses

    for level in (1,2,3,8):
        cnf = neg + [c for c in pos if len(c) <= level]
        if level == 8:
            cnf += complete_dp()
        with Glucose4(bootstrap_with=cnf, with_proof=True) as s:
            s.conf_budget(70000)
            sat = s.solve_limited()
            print("crossing cap",level,"clauses",len(cnf),"result",sat,
                  "conflicts",s.accum_stats()["conflicts"],flush=True)
            if sat is False:
                proof = s.get_proof() or []
                payload = "\n".join(" ".join(map(str,c))+" 0" for c in cnf)+"\n"
                print("UNSAT clause-stream sha256",sha256(payload.encode()).hexdigest(),
                      "proof lines",len(proof),"last",proof[-1:] if proof else [],flush=True)
                return
            if sat is None:
                continue
            model = set(s.get_model())
            blue = fixed | {e for e,x in X.items() if x in model}
            assert not any(all(e in blue for e in cycle(t)) for t in combinations(V,4))
            f = longest(blue)
            p = max((f(u,v) for i,j in pairs for u,v in ((i,j),(j,i))), key=len)
            print("model longest red path",p,flush=True)
            if len(p) < 9:
                certify(blue)
                return
            assert level != 8
    print("Full fixed-block instance unresolved within conflict budget.",flush=True)

for p in ((9,13),(10,12)):
    experiment(p)
```
