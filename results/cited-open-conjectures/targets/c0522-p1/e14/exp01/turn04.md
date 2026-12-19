```python
from itertools import combinations
from functools import lru_cache
from hashlib import sha256
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Independently re-encode the 23 remaining profiles and check each UNSAT
# proof by reverse unit propagation, not a second satisfiability search.
profiles = [tuple(map(int, line.split())) for line in """
1 1 1 2 2 4 4 8 8 16 16
1 1 1 2 2 4 4 24 24
1 1 1 6 6 24 24
1 1 2 2 4 4 8 8 16 16
1 1 2 2 4 4 8 8 16 17
1 1 2 2 4 4 24 24
1 1 2 2 4 4 24 25
1 1 2 2 4 5 24 24
1 1 6 6 24 24
1 1 6 6 24 25
1 2 2 4 4 8 8 17 17
1 2 2 4 4 8 9 16 17
1 2 2 4 5 24 25
1 2 2 5 5 24 24
1 2 2 5 5 24 24
""".strip().splitlines()]
profiles[14] = (1,2,3,4,5,24,24)
profiles += [
    (1,6,7,24,25), (2,2,4,4,8,8,17,17), (2,2,4,4,8,9,17,17),
    (2,2,4,5,8,9,16,17), (2,2,5,5,24,24), (2,2,5,5,24,25),
    (2,3,4,5,24,25), (2,3,5,5,24,24),
]
assert len(set(profiles)) == len(profiles) == 23

def bits(m):
    while m:
        a = m & -m
        yield a
        m ^= a

def choose(m, k):
    if 0 <= k <= m.bit_count():
        for q in combinations(bits(m), k):
            yield sum(q)

def formula(C):
    col = (30,) + (31,)*6 + C
    n = len(col)
    Uext = (1 << n)-1
    ng = [sum(1 << j for j,c in enumerate(col) if not (c >> i & 1))
          for i in range(5)]
    pool, cnf = IDPool(), []
    one = pool.id()
    cnf.append([one])

    def edge(i,j):
        return pool.id(('g', min(i,j), max(i,j)))

    for i,c in enumerate(col):
        miss = [-edge(i,j) for j in range(n) if i != j]
        cap = 9-c.bit_count()
        if cap < len(miss):
            cnf.extend(CardEnc.atmost(miss, cap, vpool=pool,
                                      encoding=EncType.seqcounter).clauses)
    # Relabel the six indistinguishable B-y vertices along a root matching.
    for i in (1,3,5):
        cnf.append([edge(i,i+1)])

    @lru_cache(None)
    def pm(S):
        assert S.bit_count() % 2 == 0
        if not S:
            return one
        i = S.bit_length()-1
        T = S ^ (1 << i)
        if T.bit_count() == 1:
            return edge(i,T.bit_length()-1)
        p, terms = pool.id(), []
        for b in bits(T):
            g, q = edge(i,b.bit_length()-1), pm(T^b)
            z = pool.id()
            cnf.extend(([-z,g], [-z,q], [z,-g,-q], [-z,p]))
            terms.append(z)
        cnf.append([-p]+terms)
        return p

    @lru_cache(None)
    def inject(K,T):
        # Rows K all use distinct exterior partners; return unused exterior.
        if not K:
            return frozenset([T])
        a = K & -K
        return frozenset(R for b in bits(ng[a.bit_length()-1] & T)
                         for R in inject(K^a,T^b))

    @lru_cache(None)
    def residuals(I,T,e):
        out = set()
        J = I
        while True:
            # J is covered internally. In a clique minus e, the only
            # failing even subset is exactly the two endpoints of e.
            if J.bit_count() % 2 == 0 and not (e and J == e):
                out.update(inject(I^J,T))
            if not J:
                return frozenset(out)
            J = (J-1) & I

    required = set()
    for u,v in combinations(range(5),2):
        e = (1<<u) | (1<<v)
        A = e
        R = sum(1<<j for j,c in enumerate(col) if c&e)
        for a in range(5):
            if A.bit_count()+R.bit_count() >= 12:
                break
            A |= 1<<a
        options = []
        for s in range(2,A.bit_count()+1):
            for I in choose(A,s):
                if I&e != e:
                    continue
                for T in choose(R,12-s):
                    avoid = residuals(I,T,e)
                    if 126 in avoid or not residuals(I,T,0)-avoid:
                        continue
                    w = pool.id()
                    options.append(w)
                    for m in sorted(avoid):
                        cnf.append([-w,-pm(m)])
                    for k in range(7,T.bit_count()+1):
                        required.update(choose(T,k))
        cnf.append(options)

    for k in range(3):
        for D in choose(Uext ^ 127,k):
            for b in range(7-k,8):
                required.update(D|T for T in choose(127,b))
    for T in sorted(required):
        for I in choose(31,12-T.bit_count()):
            cnf.append([pm(m) for m in sorted(residuals(I,T,0))])

    pm.cache_clear()
    residuals.cache_clear()
    inject.cache_clear()
    return cnf

start = monotonic()
totals = [0,0]
fingerprint = sha256()
for i,C in enumerate(profiles):
    cnf = formula(C)
    with Solver(name='g4', bootstrap_with=cnf, with_proof=True) as search:
        assert search.solve() is False, (i,"unexpected completion")
        trace = search.get_proof()
    added = 0
    with Solver(name='m22', bootstrap_with=cnf) as check:
        for line in trace:
            if line.startswith("d "):
                continue  # Retaining proved clauses is sound for RUP.
            lits = list(map(int,line.split()))
            assert lits.pop() == 0
            ok,_ = check.propagate(assumptions=[-v for v in lits])
            assert not ok, (i,"non-RUP clause",added,lits)
            check.add_clause(lits)
            added += 1
        assert not check.propagate()[0], (i,"no terminal contradiction")
    digest = sha256(("\n".join(trace)+"\n").encode()).digest()
    fingerprint.update(digest)
    totals[0] += len(cnf)
    totals[1] += added
    print(i,"clauses",len(cnf),"checked RUP additions",added,flush=True)
print("All 23 contradictions verified; totals",totals,
      "aggregate trace SHA256",fingerprint.hexdigest(),
      "seconds",round(monotonic()-start,1))
```
