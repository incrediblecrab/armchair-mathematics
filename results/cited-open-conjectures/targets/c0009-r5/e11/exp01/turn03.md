```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from pysat.solvers import Glucose4

V = range(28)
block = [0]*7 + [1]*9 + [2]*5 + [3]*7
pairs = list(combinations(V, 2))
cross = [e for e in pairs if block[e[0]] != block[e[1]]]
X = {e:i+1 for i,e in enumerate(cross)}
ranks = ((0,8,1,7,2,6,3,5,4), (8,0,7,1,6,2,5,3,4))
alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZab"

def edge(i,j):
    return (i,j) if i<j else (j,i)

def experiment(partner):
    fixed = {(7,9),partner}
    papers = {}
    def direct(p):
        # Substitute the prescribed intrablock colors into a single paper clause.
        if len(p)==4:
            assert tuple(sorted(set(p))) == p
            es = [edge(i,j) for i,j in zip(p,p[1:]+p[:1])]
            if any(e not in X and e not in fixed for e in es):
                return None
            return tuple(sorted(-X[e] for e in es if e in X))
        assert len(p)==9 and len(set(p))==9
        ordered = sorted(p)
        assert tuple(ordered.index(i) for i in p) in ranks
        es = [edge(i,j) for i,j in zip(p,p[1:])]
        if any(e in fixed for e in es):
            return None
        return tuple(sorted(X[e] for e in es if e in X))

    for t in combinations(V,4):
        c = direct(t)
        if c is not None:
            papers.setdefault(c,t)
    print("internal blue",sorted(fixed),"distinct cycle clauses",len(papers),flush=True)

    def separate(blue,cap):
        @lru_cache(None)
        def best(i,j,n):
            a,b = edge(i,j)
            if b-a+1<n or (a,b) in blue:
                return None
            w = int((a,b) in X)
            if n==2:
                return w,(i,j)
            opt = None
            for k in range(a+1,b):
                tail = best(j,k,n-1)
                if tail is not None and (opt is None or tail[0]+w < opt[0]):
                    opt = w+tail[0],(i,)+tail[1]
                    if opt[0]==w:
                        break
            return opt
        violations = {}
        for a,b in pairs:
            for i,j in ((a,b),(b,a)):
                hit = best(i,j,9)
                if hit is not None and hit[0]<=cap:
                    c = direct(hit[1])
                    assert c is not None and len(c)==hit[0]
                    violations[c] = hit[1]
        return violations

    with Glucose4(bootstrap_with=list(papers)) as s:
        for cap in range(1,9):
            models = 0
            while s.solve():
                blue = fixed | {e for e,x in X.items() if x in (m:=model)} if False else None
                model = set(s.get_model())
                blue = fixed | {e for e,x in X.items() if x in model}
                models += 1
                new = separate(blue,cap)
                if not new:
                    break
                assert not (new.keys() & papers.keys())
                for c,p in new.items():
                    s.add_clause(c)
                    papers[c] = p
            else:
                print("first UNSAT crossing cap",cap,"models at this cap",models,flush=True)
                break
            print("SAT crossing cap",cap,"models",models,flush=True)
        else:
            raise AssertionError("Unexpected avoiding coloring: "+repr(sorted(blue)))

    # Extract actual copies, not interval-DP constraints. Greedily remove redundant copies.
    clauses = list(papers)
    first = len(X)+1
    guarded = [list(c)+[-(first+i)] for i,c in enumerate(clauses)]
    with Glucose4(bootstrap_with=guarded) as s:
        assert not s.solve(assumptions=list(range(first,first+len(clauses))))
        core = set(s.get_core())
        for h in sorted(core):
            if h in core and not s.solve(assumptions=sorted(core-{h})):
                core = set(s.get_core())
    obs = sorted((papers[clauses[h-first]] for h in core),key=lambda p:(len(p),p))
    small = [direct(p) for p in obs]
    assert all(c is not None for c in small)

    # Independent exhaustive Boolean check, with only units and binary branching.
    tree = Counter()
    def refute(cnf,depth=0):
        tree["max_depth"] = max(tree["max_depth"],depth)
        while True:
            if () in cnf:
                tree["conflict_leaves"] += 1
                return True
            if not cnf:
                return False
            units = {c[0] for c in cnf if len(c)==1}
            if not units:
                break
            if any(-u in units for u in units):
                tree["conflict_leaves"] += 1
                return True
            cnf = [tuple(x for x in c if -x not in units)
                   for c in cnf if units.isdisjoint(c)]
        freq = Counter(abs(x) for c in cnf for x in c)
        v = min(freq,key=lambda x:(-freq[x],x))
        tree["splits"] += 1
        return refute(cnf+[(v,)],depth+1) and refute(cnf+[(-v,)],depth+1)
    assert refute(small)
    print("core counts (cycle, path)",sum(len(p)==4 for p in obs),sum(len(p)==9 for p in obs),
          "path crossing histogram",sorted(Counter(len(direct(p)) for p in obs if len(p)==9).items()),
          "independent DPLL",dict(tree),flush=True)
    words = ["".join(alphabet[i] for i in p) for p in obs]
    print("core copies; alphabet A..Z,a,b = 0..27; traversal order:")
    print(" ".join(words),flush=True)
    print("core sha256",sha256(" ".join(words).encode()).hexdigest(),flush=True)

for p in ((9,13),(10,12)):
    experiment(p)
```
