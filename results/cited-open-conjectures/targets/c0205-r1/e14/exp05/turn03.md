```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from math import factorial, prod
from hashlib import sha256
from time import monotonic
from pysat.solvers import Glucose4, Minisat22

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def forests(m):
    # Enumerate sorted heavy rows, quotient by column permutations, and count
    # labelled matrices by restoring both the column orbit and the row order.
    masks = [x for x in range(1 << m) if x.bit_count() <= 4]
    perm = [[sum(1 << q[j] for j in bits(x)) for x in range(1 << m)]
            for q in permutations(range(m))]
    seen = set()
    for H in combinations_with_replacement(masks,m):
        h = sum(x.bit_count() for x in H)
        if not m <= h < 2*m or H in seen:
            continue
        if any(sum(x >> a & 1 for x in H)>4 for a in range(m)):
            continue
        orbit = {tuple(sorted(t[x] for x in H)) for t in perm}
        seen.update(orbit)
        par = list(range(2*m))
        def find(i):
            while par[i]!=i:
                i = par[i]
            return i
        cycle = False
        for b,row in enumerate(H,m):
            for a in bits(row):
                i,j = find(b),find(a)
                if i==j:
                    cycle = True
                par[i] = j
        if not cycle:
            weight = len(orbit)*factorial(m)//prod(factorial(k) for k in Counter(H).values())
            yield h,H,weight

def exact(X,k):
    if not 0<=k<=len(X):
        yield []
    else:
        for c in combinations(X,k+1):
            yield [-a for a in c]
        for c in combinations(X,len(X)-k+1):
            yield list(c)

def reach(rows,live,i):
    seen = todo = 1 << i
    while todo:
        b = todo & -todo
        todo ^= b
        add = rows[b.bit_length()-1] & live & ~seen
        todo |= add
        seen |= add
    return seen

def badcuts(rows):
    n = len(rows)
    rev = [sum(1 << i for i in range(n) if rows[i] >> j & 1) for j in range(n)]
    for k in (0,1,2):
        for S in combinations(range(n),k):
            live = (1 << n)-1-sum(1 << i for i in S)
            i = next(bits(live))
            L = reach(rows,live,i)
            if L!=live:
                yield L,live^L
            else:
                R = reach(rev,live,i)
                if R!=live:
                    yield live^R,R

def rup(F,proof):
    # Independent engine, propagation only. Keeping deleted clauses is sound.
    count = 0
    digest = sha256()
    with Minisat22(bootstrap_with=F) as ck:
        for line in list(proof or [])+['0']:
            if line.startswith('d '):
                continue
            c = list(map(int,line.split()))
            assert c.pop()==0
            ok,_ = ck.propagate(assumptions=[-x for x in c])
            assert not ok, ("non-RUP",count,line)
            digest.update((' '.join(map(str,c))+' 0\n').encode())
            count += 1
            if not c:
                return count,digest.hexdigest()
            ck.add_clause(c)

def trial(m,H,avoid,budget):
    p,n = 2*m,2*m+1
    V = range(n)
    A,B = set(range(m)),set(range(m,2*m))
    E = {(b,a) for b,row in enumerate(H,m) for a in bits(row)}
    F = []
    def arc(i,j): return 1+i*n+j
    def fixed(i,j): return i in B and j in A
    def cut(L,R):
        if not any(i in L and j in R for i,j in E):
            F.append([arc(i,j) for i in sorted(L) for j in sorted(R) if not fixed(i,j)])
    for i in V:
        F.extend(exact([arc(i,j) for j in V if i!=j and not fixed(i,j)],
                       3+(i in B)-sum(u==i for u,v in E)))
        F.extend(exact([arc(j,i) for j in V if i!=j and not fixed(j,i)],
                       3+(i in A)-sum(v==i for u,v in E)))
    for S in combinations(V,2):
        for U in (A,B,A|{p},B|{p}):
            cut(U-set(S),set(V)-U-set(S))
    cols = [sum(1 << b for b in range(m) if H[b] >> a & 1) for a in range(m)]
    for base,prof in ((0,cols),(m,H)):
        for t in sorted(set(prof)):
            g = [base+i for i,x in enumerate(prof) if x==t]
            for i,j in zip(g,g[1:]):
                x,y,a,b = arc(i,p),arc(j,p),arc(p,i),arc(p,j)
                F.extend(([-x,y],[x,y,-a,b],[-x,-y,-a,b]))
    for z,(u,v) in enumerate(sorted(E)):
        def ids(t): return [1+n*n+(3*z+t)*n+i for i in V]
        L,S,R = ids(0),ids(1),ids(2)
        F.extend(([L[u]],[R[v]]))
        if avoid:
            F.extend(([-S[p]],[-arc(u,p),-arc(p,v)]))
        for i in V:
            F.extend(([L[i],S[i],R[i]],[-L[i],-S[i]],[-L[i],-R[i]],[-S[i],-R[i]]))
        F.extend(exact([S[i] for i in V if i not in (u,v) and not(avoid and i==p)],2))
        for i in V:
            for j in V:
                if i==j or i==v or j==u or (i,j)==(u,v):
                    continue
                if fixed(i,j):
                    if (i,j) in E:
                        F.append([-L[i],-R[j]])
                else:
                    F.append([-L[i],-R[j],-arc(i,j)])
    while True:
        with Glucose4(bootstrap_with=F,with_proof=True) as s:
            s.conf_budget(budget)
            ans = s.solve_limited()
            if ans is None:
                return "unknown",None
            if ans is False:
                count,key = rup(F,s.get_proof())
                fkey = sha256(repr(F).encode()).hexdigest()
                return "unsat",(count,fkey,key)
            model = set(s.get_model())
        rows = [sum(1 << j for j in V if i!=j and
                    ((i,j) in E if fixed(i,j) else arc(i,j) in model)) for i in V]
        bad = sorted(set(badcuts(rows)))
        if not bad:
            assert [(r.bit_count(),sum(t>>i&1 for t in rows)) for i,r in enumerate(rows)] == [
                (3+(i in B),3+(i in A)) for i in V]
            witnesses = {}
            for u,v in sorted(E):
                r = rows.copy()
                r[u] ^= 1 << v
                choices = [S for S in combinations(sorted(set(V)-{u,v}),2)
                           if not reach(r,(1<<n)-1-sum(1<<j for j in S),u) >> v & 1]
                assert choices
                witnesses[u,v] = next((S for S in choices if p not in S),choices[0])
            assert not avoid or all(p not in S for S in witnesses.values())
            return "sat",(rows,witnesses)
        for L,R in bad:
            cut(set(bits(L)),set(bits(R)))

start = monotonic()
for m in (4,5):
    cases = sorted(forests(m))
    stats,weights = Counter(),Counter()
    unresolved = []
    manifest = sha256()
    additions = 0
    best = None
    for idx,(h,H,weight) in enumerate(cases):
        weights[h] += weight
        if monotonic()-start>242:
            print("stopped before orbit",idx,"of",len(cases),flush=True)
            break
        # First test seed minimality without the splice restriction. A checked
        # refutation here already refutes the root-avoiding version.
        for avoid,budget in ((False,18000),(True,180000)):
            status,data = trial(m,H,avoid,budget)
            stats[h,avoid,status] += 1
            if status=="unsat":
                count,fkey,key = data
                additions += count
                manifest.update(repr((m,H,weight,avoid,count,fkey,key)).encode()+b'\n')
                break
            if status=="sat":
                rows,W = data
                good = sum(2*m not in S for S in W.values())
                if best is None or h-good<best[0]:
                    best = h-good,rows,W
                    print("minimal seed control",m,"h",h,"root-avoiding",good,
                          "rows",rows,"separators",W,flush=True)
                if avoid:
                    raise SystemExit("splice candidate above")
            if avoid:
                unresolved.append(H)
    print("m",m,"orbits",len(cases),"labelled forests by h",sorted(weights.items()),
          "counts (h,require avoidance,status)",sorted(stats.items()),
          "unresolved",unresolved,"RUP additions including empty clauses",additions,
          "manifest",manifest.hexdigest(),"elapsed",round(monotonic()-start,2),flush=True)
```
