```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from time import monotonic
from pysat.solvers import Glucose4

def matrices(m):
    # Row and column permutations relabel the two distinct degree classes.
    masks = [x for x in range(1 << m) if x.bit_count() <= 4]
    remap = [[sum(1 << perm[j] for j in range(m) if x >> j & 1)
              for x in range(1 << m)] for perm in permutations(range(m))]
    seen = set()
    cases = []
    for H in combinations_with_replacement(masks, m):
        h = sum(x.bit_count() for x in H)
        if h < m or H in seen:
            continue
        if any(sum(x >> j & 1 for x in H) > 4 for j in range(m)):
            continue
        orbit = {tuple(sorted(t[x] for x in H)) for t in remap}
        seen.update(orbit)
        par = list(range(2*m))
        def find(a):
            while par[a] != a:
                a = par[a]
            return a
        forest = True
        for b,row in enumerate(H):
            for a in range(m):
                if row >> a & 1:
                    i,j = find(b+m),find(a)
                    if i == j:
                        forest = False
                    par[i] = j
        cases.append((not forest,h,H))
    return sorted(cases)

def exact(lits, k):
    if not 0 <= k <= len(lits):
        yield []
    else:
        for c in combinations(lits,k+1):
            yield [-a for a in c]
        yield from combinations(lits,len(lits)-k+1)

def reach(rows,live,u):
    todo = seen = 1 << u
    while todo:
        b = todo & -todo
        todo ^= b
        add = rows[b.bit_length()-1] & live & ~seen
        todo |= add
        seen |= add
    return seen

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def badcuts(rows):
    n = len(rows)
    rev = [sum(1 << i for i in range(n) if rows[i] >> j & 1) for j in range(n)]
    for k in (0,1,2):
        for S in combinations(range(n),k):
            live = (1 << n)-1-sum(1 << i for i in S)
            i = next(bits(live))
            L = reach(rows,live,i)
            if L != live:
                yield L,live^L
            else:
                R = reach(rev,live,i)
                if R != live:
                    yield live^R,R

def solve(m,H,budget):
    p,n = 2*m,2*m+1
    V = range(n)
    A,B = set(range(m)),set(range(m,2*m))
    E = {(b+m,a) for b,row in enumerate(H) for a in bits(row)}
    F = []
    def arc(i,j): return 1+i*n+j
    for i in V:
        F.extend(exact([arc(i,j) for j in V if j!=i and not(i in B and j in A)],
                       3+(i in B)-sum(b==i for b,a in E)))
        F.extend(exact([arc(j,i) for j in V if j!=i and not(j in B and i in A)],
                       3+(i in A)-sum(a==i for b,a in E)))
    # These are actual deletion tests, not a forest/charge bound.
    for S in combinations(V,2):
        for U in (A,B,A|{p},B|{p}):
            L,R = U-set(S),set(V)-U-set(S)
            if not any(i in L and j in R for i,j in E):
                F.append([arc(i,j) for i in L for j in R if not(i in B and j in A)])
    # Within a twin class of the fixed matrix, order the two root-incidence bits.
    cols = [sum(1 << b for b in range(m) if H[b] >> a & 1) for a in range(m)]
    for part,profiles in ((0,cols),(m,H)):
        for t in set(profiles):
            group = [part+i for i,s in enumerate(profiles) if s==t]
            for i,j in zip(group,group[1:]):
                x,y = arc(i,p),arc(j,p)
                a,b = arc(p,i),arc(p,j)
                F.extend(([-x,y],[x,y,-a,b],[-x,-y,-a,b]))
    for z,(u,v) in enumerate(sorted(E)):
        F.append([-arc(u,p),-arc(p,v)])
        def ids(t): return [n*n+1+(3*z+t)*n+i for i in V]
        L,S,R = ids(0),ids(1),ids(2)
        F.extend(([L[u]],[R[v]],[-S[p]]))
        for i in V:
            F.extend(([L[i],S[i],R[i]],[-L[i],-S[i]],[-L[i],-R[i]],[-S[i],-R[i]]))
        F.extend(exact([S[i] for i in V if i not in (p,u,v)],2))
        for i in V:
            if i==v: continue
            for j in V:
                if i==j or j==u or (i,j)==(u,v): continue
                if i in B and j in A:
                    if (i,j) in E: F.append([-L[i],-R[j]])
                else:
                    F.append([-L[i],-R[j],-arc(i,j)])
    # No fragment-disjointness constraints, even for cyclic matrices.
    with Glucose4(bootstrap_with=F) as s:
        while True:
            s.conf_budget(budget)
            ans = s.solve_limited()
            if ans is not True:
                return ('unsat' if ans is False else 'unknown'),None
            model = set(s.get_model())
            rows = [sum(1 << j for j in V if i!=j and
                        ((i,j) in E if i in B and j in A else arc(i,j) in model)) for i in V]
            bad = set(badcuts(rows))
            if not bad:
                return 'seed',rows
            for L,R in bad:
                assert not any((L >> i & 1) and (R >> j & 1) for i,j in E)
                s.add_clause([arc(i,j) for i in bits(L) for j in bits(R)
                              if not(i in B and j in A)])

def certify(rows):
    p = len(rows)-1
    m = p//2
    pred = [i for i in range(p) if rows[i] >> p & 1]
    succ = list(bits(rows[p]))
    def witness(r,i,j,exclude=()):
        h = r.copy()
        h[i] ^= 1 << j
        for S in combinations(sorted(set(range(len(r)))-{i,j}-set(exclude)),2):
            live = (1 << len(r))-1-sum(1 << v for v in S)
            if not (reach(h,live,i) >> j & 1):
                return S
    seedw = {(i,j):witness(rows,i,j,[p]) for i in range(m,p)
             for j in bits(rows[i]) if j<m}
    assert all(v is not None for v in seedw.values()) and not list(badcuts(rows))
    print("seed",rows,"witnesses",seedw,flush=True)
    for targets in permutations(succ):
        r = [(rows[i] & ((1 << p)-1)) << (k*p) for k in (0,1) for i in range(p)]
        for k in (0,1):
            for i,j in zip(pred,targets):
                r[k*p+i] |= 1 << ((1-k)*p+j)
        bad = list(badcuts(r))
        if bad: continue
        deg = [(x.bit_count(),sum(y >> i & 1 for y in r)) for i,x in enumerate(r)]
        assert (3,3) not in deg and set(deg)=={(3,4),(4,3)}
        W = {(i,j):witness(r,i,j) for i in range(2*p) for j in bits(r[i])}
        if all(v is not None for v in W.values()):
            print("COUNTEREXAMPLE rows",r,"degrees",deg,"deletion sets passed",
                  1+2*p+(2*p)*(2*p-1)//2,"arc count",len(W),"heavy witnesses",
                  {e:v for e,v in W.items() if deg[e[0]][0]==deg[e[1]][1]==4},flush=True)
            return
    print("No certified double for the tested matchings",flush=True)

start = monotonic()
for m in (4,5):
    cases = matrices(m)
    stats = Counter()
    unknown = []
    print("m",m,"matrix orbits",Counter("cyclic" if c else "forest" for c,h,H in cases),
          flush=True)
    for idx,(cyclic,h,H) in enumerate(cases):
        if monotonic()-start > 235:
            print("stopped before index",idx,"of",len(cases),flush=True)
            break
        status,r = solve(m,H,3000 if cyclic else 120000)
        stats[cyclic,h,status] += 1
        if status=='unknown': unknown.append((idx,H))
        if r is not None:
            certify(r)
            break
    print("counts (cyclic,h,status)",sorted(stats.items()),"unfinished",len(unknown),
          "first 100",unknown[:100],"elapsed",round(monotonic()-start,2),flush=True)
```
