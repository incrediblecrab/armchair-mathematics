```python
from itertools import combinations
from collections import Counter
from time import monotonic
from hashlib import sha256
from random import Random
from pysat.solvers import Solver

def pairs(n):
    return list(combinations(range(n), 2))

def formula(n, k):
    es = pairs(n)
    v = {e:i+1 for i,e in enumerate(es)}
    clauses = [[-v[e] for e in combinations(q, 2)]
               for q in combinations(range(n), k)]
    for a,b,c,d,e,f in combinations(range(n), 6):
        clauses.append([v[a,f], v[b,f], v[b,e], v[c,e], v[c,d]])
    return es, clauses

def inspect(n, k, mask):
    red = {e for i,e in enumerate(pairs(n)) if mask >> i & 1}
    ks = [q for q in combinations(range(n), k)
          if all(e in red for e in combinations(q, 2))]
    aps = []
    for q in combinations(range(n), 6):
        walk = [q[i] for i in (0,5,1,4,2,3)]
        if all(tuple(sorted(e)) not in red for e in zip(walk, walk[1:])):
            aps.append(q)
    deg = [sum(i in e for e in red) for i in range(n)]
    return ks, aps, deg

seed = int("ac6ddbb66dfbbdb7b696ffefbedf15bfaf9a25f3ffefbbfdf77af9ff7ffba07f3d0cffddc0",16)
red25 = {e for i,e in enumerate(pairs(25)) if seed >> i & 1}
K,A,D = inspect(25,5,seed)
print("25 seed:",len(K), "red K5;",len(A),"blue AP6;", A, "degrees", D, flush=True)

def induced(S):
    S = sorted(S)
    return sum(1 << i for i,(x,y) in enumerate(pairs(len(S))) if (S[x],S[y]) in red25)

# Start from actual ordered red neighbourhoods. If one is too short,
# try inserting vertices without changing the order of the neighbourhood.
rng = Random(422)
candidates = set()
for p in range(25):
    T = [x for x in range(25) if tuple(sorted((p,x))) in red25]
    if len(T) >= 18:
        candidates.update(tuple(q) for q in combinations(T,18))
    elif len(T) >= 16:
        outside = sorted(set(range(25))-set(T)-{p})
        candidates.update(tuple(sorted(T+list(q))) for q in combinations(outside,18-len(T)))
source = []
for S in sorted(candidates):
    m = induced(S)
    # On a subset of the seed, only the previously identified blue paths can occur.
    bad_a = sum(set(q).issubset(S) for q in A)
    bad_k = sum(all(e in red25 for e in combinations(q,2)) for q in combinations(S,4))
    source.append((bad_k+bad_a,m,S))
source.sort()
es, cf = formula(18,4)
def certify18(m):
    K,A,D = inspect(18,4,m)
    assert not K and not A
    print("18 CERT",hex(m),"red edges",m.bit_count(),"red K4",len(K),
          "blue AP6",len(A),"max red degree",max(D),flush=True)

if source and not source[0][0]:
    certify18(source[0][1])
else:
    if not source:
        S = tuple(range(18))
        source = [(None,induced(S),S)]
    print("18 seed candidates",len(source),"best",source[0][0],flush=True)
    t = monotonic()
    with Solver(name='m22',bootstrap_with=cf) as s:
        done = False
        for trial in range(500):
            _,m,_ = source[trial % min(12,len(source))]
            phases = [i+1 if m >> i & 1 else -(i+1) for i in range(len(es))]
            s.set_phases(phases)
            Kbad,Abad,_ = inspect(18,4,m)
            hit = set()
            for q in sorted(Kbad+Abad,key=len):
                if not hit.intersection(q):
                    hit.add(rng.choice(q))
            free = hit | set(rng.sample(range(18), min(18,2+trial//12)))
            fixed = [phases[i] for i,e in enumerate(es) if free.isdisjoint(e)]
            s.conf_budget(3000)
            if s.solve_limited(assumptions=fixed) is True:
                pos = set(s.get_model())
                certify18(sum(1<<i for i in range(len(es)) if i+1 in pos))
                done = True
                break
            if monotonic()-t > 65:
                break
        if not done:
            print("18 unresolved; no UNSAT inference from restricted repairs",flush=True)

# The 12 ordered neighbours of a degree-12 pivot at N=19 must be
# among these graphs, with no restriction on the gaps between neighbours.
es, cf = formula(12,3)
catalogue = []
hist = Counter()
t = monotonic()
exhausted = False
with Solver(name='g4', bootstrap_with=cf) as s:
    while len(catalogue)<40000 and monotonic()-t<110:
        s.conf_budget(15000)
        ans = s.solve_limited()
        if ans is None:
            continue
        if not ans:
            exhausted = True
            break
        pos = set(s.get_model())
        m = sum(1<<i for i in range(len(es)) if i+1 in pos)
        catalogue.append(m)
        hist[m.bit_count()] += 1
        s.add_clause([-(i+1) if m>>i&1 else i+1 for i in range(len(es))])
print("12 catalogue",len(catalogue),"red-edge histogram",sorted(hist.items()),
      "solver exhausted",exhausted,"seconds",round(monotonic()-t,2),flush=True)
print("12 examples",[hex(m) for m in sorted(catalogue)[:8]],flush=True)
if catalogue:
    m=catalogue[0]
    K,A,D=inspect(12,3,m)
    assert not K and not A
    print("12 checked example",hex(m),"degrees",D,flush=True)
if exhausted:
    # Certify coverage separately: block exactly the listed masks, generate
    # a new refutation, then check every addition by unit propagation.
    blocked = [[-(i+1) if m>>i&1 else i+1 for i in range(len(es))] for m in catalogue]
    with Solver(name='g4',bootstrap_with=cf+blocked,with_proof=True) as s:
        assert not s.solve()
        proof = s.get_proof()
    added=0
    empty=False
    with Solver(name='m22',bootstrap_with=cf+blocked) as check:
        for line in proof:
            w=line.split()
            if not w or w[0]=='d':
                continue
            assert w[-1]=='0'
            cl=list(map(int,w[:-1]))
            ok,_=check.propagate(assumptions=[-x for x in cl])
            assert not ok, ("non-RUP addition",added,cl)
            check.add_clause(cl)
            added+=1
            empty |= not cl
        if not empty:
            assert not check.propagate()[0]
    print("12 coverage RUP checked",added,"catalogue SHA256 (sorted 9-byte LE masks)",
          sha256(b''.join(m.to_bytes(9,'little') for m in sorted(catalogue))).hexdigest(),flush=True)
```
