```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb
from pysat.solvers import Solver

# A parity certificate can use more than the Davenport/subgroup test.
# Reserve 32 terms of each of the n large types, plus 16 more at J.
# From the remainder keep exactly R=187+32*k indexed terms (k=0,1,2).
# Seek a polynomial f on (t,x) with f(0,0)=1, where a remainder selection
# has length 32*t and sum 32*x. Require f=0 on every noncompletable cell.
# Use monomials binom(t,j)*prod_{i in A} x_i with j+|A|<=k, over F2.
#
# Multiplying by the indicators of zero low five bits in length and
# the five coordinates costs at most 6*31 in Boolean degree. Digit b
# of any sum of selected integers has degree <=2**b: take coefficient
# of z**(2**b) in prod_i (1+y_i*((1+z)**a_i-1)), y_i in {0,1}.
# Hence the resulting Boolean polynomial has degree <=186+32*k < R.
# Its sum over all indexed subsets vanishes mod 2. Its value at the
# empty subset is 1, so some NONEMPTY selection must complete a target.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b

def sx(cols):
    a = [0]
    for v in cols:
        a += [x^v for x in a]
    return a

def orbits(r,n):
    free = [x for x in range(1<<(r+1)) if x.bit_count()>1 and x.bit_count()%2]
    pos = {x:i for i,x in enumerate(free)}
    def tab(f):
        ys = [1<<pos[f(x)] for x in free]
        return [sx(ys[j:j+8]) for j in range(0,len(ys),8)]
    def apply(t,x):
        z = 0
        for row in t:
            z ^= row[x&255]
            x >>= 8
        return z
    swap = []
    for j in range(r):
        m = 3<<j
        swap.append(tab(lambda x: x^m if (x&m).bit_count()==1 else x))
    ex = []
    for v in free:
        moves = []
        for j in bits(v):
            b = 1<<j
            moves.append(tab(lambda x: x^(v^b) if x!=v and x&b else x))
        ex.append(moves)
    pool = {sum(1<<j for j in c) for c in combinations(range(len(free)),n-r-1)}
    while pool:
        a = pool.pop()
        count,stack = 0,[a]
        while stack:
            x = stack.pop()
            count += 1
            for ts in [swap]+[ex[j] for j in bits(x)]:
                for tr in ts:
                    y = apply(tr,x)
                    if y in pool:
                        pool.remove(y)
                        stack.append(y)
        yield (0,)+tuple(1<<j for j in range(r))+tuple(free[j]>>1 for j in bits(a)),count

FULL = 2**32-1
MON = [[(j,a) for j in range(k+1) for a in range(32) if j+a.bit_count()<=k]
       for k in range(3)]
ROW = [[[sum(1<<i for i,(j,a) in enumerate(M) if t&j==j and x&a==a)
          for x in range(32)] for t in range(8)] for M in MON]
assert all(row[0][0]==1 for row in ROW)
def insert(B,v):
    while v:
        j = v.bit_length()-1
        if not B[j]:
            B[j] = v
            return
        v ^= B[j]

@lru_cache(maxsize=60000)
def localbasis(k,t,holes):
    B = [0]*len(MON[k])
    for x in bits(holes):
        insert(B,ROW[k][t][x])
        if B[0]:
            return (1,)
    return tuple(v for v in B if v)

@lru_cache(maxsize=40000)
def cert(k,coverage):
    # f exists iff evaluation at the empty cell is not in the span
    # of evaluation rows at noncompletable positive lengths.
    assert len(coverage)==5+k
    B = [0]*len(MON[k])
    for t in sorted(range(1,6+k),key=lambda t:(t%4,t)):
        for v in localbasis(k,t,FULL^coverage[t-1]):
            insert(B,v)
            if B[0]:
                return False
    # Independently build a dual witness, check every forbidden cell.
    f = 1
    for j in range(1,len(B)):
        if (f&B[j]).bit_count()%2:
            f |= 1<<j
    assert f&1
    assert all(not ((f&ROW[k][t][x]).bit_count()%2)
               for t,M in enumerate(coverage,1) for x in bits(FULL^M))
    return True

@lru_cache(maxsize=40000)
def shifts(a):
    return [sum(1<<(x^v) for x in bits(a)) for v in range(32)]

def screen(p,r,hs):
    n = len(p)
    d = n-r-1
    alln = (1<<n)-1
    w = [s.bit_count() for s in range(alln+1)]
    by = [[s for s in range(alln+1) if w[s]==i] for i in range(n+1)]
    px = sx(p)
    Hs = [s for h in hs for s in by[h]]
    ALL = (1<<len(Hs))-1
    cov = [0]*(alln+1)
    for i,H in enumerate(Hs):
        cov[H] = 1<<i
    for j in range(n):
        for s in range(alln+1):
            if not (s>>j)&1:
                cov[s] |= cov[s | 1<<j]

    @lru_cache(None)
    def layer(M,j):
        if not 0<=j<=w[M]:
            return 0
        a = 0
        for s in by[j]:
            if M&s==s:
                a |= 1<<px[s]
        return a

    base = tuple(layer(alln,2-t)|layer(alln,10-t) for t in range(1,8))
    stat = Counter()
    if layer(alln,10)&1 or any(cert(k,base[:5+k]) for k in range(3)):
        for h in hs:
            stat[h,'32-block certificate'] += comb(n,h)
        return stat

    # For an even dependency U, take ONE 16-packet at each type in U.
    # This adds w(U)/2 length units and a shift v=carry+xor_U(high).
    # All n types still provide independent optional 32-blocks except
    # those in U\J. J must be heavy; no assumption on high digits.
    # Different reserve choices may be used for different actual labels.
    forbid = [[0]*32 for _ in range(1<<d)]
    pure = [[0]*32 for _ in range(1<<d)]
    for u,x in enumerate(px):
        if x or w[u]%2:
            continue
        m = u>>(r+1)
        carry = sum(((sum((p[i]>>j)&1 for i in bits(u))//2)&1)<<j for j in range(5))
        # Also keep the exact core-only C4 tests, including mixed counts.
        for t in (4,20):
            z = (t-w[u])//2
            if 0<=z<=n:
                for s in by[z]:
                    pure[m][carry^px[s]] |= cov[u&s]
        if not u:
            continue
        J = u
        while True:
            if cov[J] and 635-32*n-16*w[J]>=187:
                M = alln^(u&~J)
                half = w[u]//2
                extra = [shifts(layer(M,2-t-half)|layer(M,10-t-half)) for t in range(1,8)]
                ks = [k for k in (2,1,0) if 635-32*n-16*w[J]>=187+32*k]
                for v in range(32):
                    y = carry^v
                    if forbid[m][y]&cov[J]==cov[J]:
                        continue
                    passed = v==0 and (layer(M,2-half)|layer(M,10-half))&1
                    # An odd-support packet-only success at length 64/320.
                    if (layer(M,2-half)|layer(M,10-half))>>v&1:
                        passed = True
                    if not passed:
                        coverage = tuple(b|row[v] for b,row in zip(base,extra))
                        passed = any(cert(k,coverage[:5+k]) for k in ks)
                    if passed:
                        forbid[m][y] |= cov[J]
            if not J:
                break
            J = (J-1)&u

    def var(m,j):
        return 5*(m-1)+j+1
    clauses = []
    for m in range(1,1<<d):
        b = m&-m
        if b!=m:
            for j in range(5):
                x,y,z = var(b,j),var(m^b,j),var(m,j)
                clauses.extend(([x,y,-z],[x,-y,z],[-x,y,z],[-x,-y,-z]))
    off = 5*((1<<d)-1)+1
    with Solver(name='g4',bootstrap_with=clauses) as sol:
        for i,H in enumerate(Hs):
            h = w[H]
            B = 1<<i
            if any(all(v&B for v in row) for row in forbid[1:]):
                stat[h,'single odd support excludes every high xor'] += 1
                continue
            if pure[0][0]&B:
                stat[h,'joint exact exclusion'] += 1
                continue
            A = [[not ((a|b)&B) for a,b in zip(row,pur)]
                 for row,pur in zip(forbid,pure)]
            if not all(any(row) for row in A[1:]):
                stat[h,'joint exact exclusion'] += 1
                continue
            flag = off+i
            for m,row in enumerate(A[1:],1):
                for v,ok in enumerate(row):
                    if not ok:
                        sol.add_clause([-flag]+[(-1 if v>>j&1 else 1)*var(m,j)
                                               for j in range(5)])
            ans = sol.solve(assumptions=[flag])
            if ans:
                model = set(sol.get_model())
                X = sx([sum((var(1<<a,j) in model)<<j for j in range(5)) for a in range(d)])
                assert all(A[m][X[m]] for m in range(1,1<<d))
            stat[h,'still unresolved' if ans else 'joint exact exclusion'] += 1
            sol.add_clause([-flag])
    return stat

for n,hs in [(9,(8,)),(10,(7,8))]:
    for r in (4,5):
        tot = Counter()
        for p,wt in orbits(r,n):
            out = screen(p,r,hs)
            for key,v in out.items():
                tot[key] += wt*v
        for h in hs:
            counts = {reason:v for (j,reason),v in tot.items() if j==h}
            assert sum(counts.values())==comb((1<<r)-r-1,n-r-1)*comb(n,h)
            print("large types, rank, heavy types:",n,r,h,
                  "normalized placement counts:",counts,flush=True)
```
