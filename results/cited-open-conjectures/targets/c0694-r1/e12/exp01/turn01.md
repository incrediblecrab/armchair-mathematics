```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import factorial, prod

N, K = 64, 2016
F = [factorial(i) for i in range(129)]

# Strict Frobenius arms and legs, matched by size and content sum.
def strict(k, budget, top):
    if k == 0:
        yield ()
        return
    for a in range(k - 1, min(top, budget - (k-1)*(k-2)//2) + 1):
        for rest in strict(k-1, budget-a, a-1):
            yield (a,) + rest

def shape(a, b):
    d = len(a)
    return tuple(a[i]+i+1 for i in range(d)) + tuple(
        sum(j+1+x >= i for j, x in enumerate(b))
        for i in range(d+1, b[0]+2)
    )

def mask(p):
    return sum(1 << (x+len(p)-1-i) for i, x in enumerate(p))

def normalize(x):
    return x >> ((x ^ (x+1)).bit_length()-1)

@cache
def degree(x):
    beta = []
    while x:
        t = x & -x
        beta.append(t.bit_length()-1)
        x ^= t
    n = sum(beta)-len(beta)*(len(beta)-1)//2
    return F[n]*prod(b-a for a,b in combinations(beta,2))//prod(F[a] for a in beta)

@cache
def moves(x,k):
    targets = (x >> k) & ~x
    out = []
    while targets:
        t = targets & -targets
        targets ^= t
        s = -1 if (x & ((t << k)-t)).bit_count() % 2 else 1
        out.append((normalize(x ^ t ^ (t << k)), s))
    return out

@cache
def chi(x, cycles):
    if not cycles:
        return degree(x)
    return sum(s*chi(y, cycles[1:]) for y,s in moves(x,cycles[0]))

def size(c):
    return F[N]//(F[N-sum(c)]*prod(k**v*F[v] for k,v in Counter(c).items()))

def types(m, top=None):
    if not m:
        yield ()
        return
    for k in range(min(m, m if top is None else top),1,-1):
        for tail in types(m-k,k):
            yield (k,)+tail

sq = lambda x: x*(x+1)*(2*x+1)//6
cols = []
total = 0
for d in range(1,9):
    groups = defaultdict(list)
    for a in strict(d, N-d-d*(d-1)//2, N):
        groups[sum(a),sum(x*(x+1)//2 for x in a)].append(a)
    for (w,t), arms in list(groups.items()):
        for a in arms:
            for b in groups.get((N-d-w,t), ()):
                total += 1
                if a < b:
                    continue
                p = shape(a,b)
                assert sum(p) == N
                x = mask(p)
                u = sum(map(sq,a+b))-K
                cols.append((u,degree(x),a==b,p,x))
assert total == 4488
mu = mask((32,2)+(1,)*30)
def omega(x,c):
    v,r = divmod(size(c)*chi(x,c),degree(x))
    assert not r
    return v

@cache
def base(c):
    z,r = divmod(size(c)-omega(mu,c),K)
    assert not r
    return z

print("base id,3,22:", [base(c) for c in [(),(3,),(2,2)]])
byu = defaultdict(list)
for col in cols:
    byu[col[0]].append(col)
for v in byu.values():
    v.sort(key=lambda c:(c[1],c[2]), reverse=True)
singles = byu.get(-32, [])
print("zero content:",total,"up to transpose:",len(cols),"distinct u:",len(byu),
      "range:", (min(byu),max(byu)), "singletons:",len(singles),
      "self-conjugate singletons:",sum(c[2] for c in singles))

# For unequal u's the two coefficients are unique. Count all pairs up
# to independent transposition of shapes; rank representatives for screening.
pairs = []
npairs = 0
for a,b in combinations(sorted(byu),2):
    k,r = divmod(-32-b,a-b)
    if r or k in (0,1):
        continue
    npairs += len(byu[a])*len(byu[b])
    A,B = byu[a][0],byu[b][0]
    score = A[1]*B[1]//(abs(k)*B[1]+abs(1-k)*A[1])
    pairs.append((score,k,A,1-k,B))
pairs.sort(reverse=True)
print("unequal-u two-column solutions:",npairs,"u-pairs:",len(pairs))
tests = [((1,c),) for c in singles] + [
    ((k,A),(h,B)) for _,k,A,h,B in pairs[:24]
]
small = [c for m in range(13) for c in types(m)]
passed, failures = [], Counter()
for terms in tests:
    for c in small:
        val = base(c)+sum(k*omega(A[4],c) for k,A in terms)
        if c in ((),(3,),(2,2)):
            assert val == int(not c)
        if not 0 <= val <= size(c):
            failures[c] += 1
            break
    else:
        passed.append(terms)
print("screened:",len(tests),"types through support 12:",len(small),
      "passed:",len(passed),"first failures:",dict(failures))
for terms in passed[:10]:
    print("PASS",[(k,A[3],A[0],A[1]) for k,A in terms])
if not passed:
    for terms in tests[:5]:
        bad = [(c,base(c)+sum(k*omega(A[4],c) for k,A in terms),size(c)) for c in small]
        print("FAIL",[(k,A[3],A[0]) for k,A in terms],
              next(v for v in bad if not 0<=v[1]<=v[2]))
```
