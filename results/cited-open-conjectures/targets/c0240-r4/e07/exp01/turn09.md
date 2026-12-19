```python
from collections import Counter
from itertools import combinations
from math import comb, gcd
from random import Random

def bits(x):
    while x:
        z = x & -x
        yield z.bit_length() - 1
        x ^= z

def rotate(x, t, n):
    return ((x << t) | (x >> (n-t))) & ((1 << n)-1)

# Directly test the score-to-base-family conversion on every intersecting
# I of the seven-point example, without profile saturation or a min-cut.
def audit_score():
    n = 7
    D = (1 << 0) | (1 << 1) | (1 << 3)
    B = ((1 << n)-1) ^ D
    q = 1 << B.bit_count()
    size = 1 << n
    cube = (1 << size)-1
    blocks = {rotate(B,t,n) for t in range(n)}
    hit = [any((x & A) == A for A in blocks) for x in range(size)]
    compat = [sum(1 << y for y in range(size) if hit[x & y]) for x in range(size)]
    slices = {}
    for x in range(size):
        slices[x & B] = slices.get(x & B,0) | (1 << x)
    hist = Counter()
    best_size = 0
    def visit(I, N, remaining):
        nonlocal best_size
        c = cube ^ (I | N)
        score = (q-1)*I.bit_count() - N.bit_count()
        hist[score] += 1
        best_size = max(best_size,I.bit_count())
        sl = max((c & v for v in slices.values()), key=int.bit_count)
        F = set(bits(I | sl))
        assert len(F) >= I.bit_count() + (c.bit_count()+q-1)//q
        def agrees(x,y):
            return any(not ((x ^ y) & A) for A in blocks)
        assert all(agrees(x,y) for x in F for y in F)
        for i in range(n):
            F = {x | (1 << i) if not (x >> i & 1) and (x | (1 << i)) not in F
                 else x for x in F}
        assert len(F) == (I | sl).bit_count()
        assert all(hit[x & y] for x in F for y in F)
        while remaining:
            z = remaining & -remaining
            remaining ^= z
            x = z.bit_length()-1
            visit(I | z, N | (cube ^ compat[x]), remaining & compat[x])
    visit(0,0,sum(1 << x for x in range(size) if hit[x]))
    assert max(hist) == q*best_size-size
    print("literal audit: m,B,all I,alpha,max score,count attaining it,"
          "best strictly negative score,count attaining that:",
          n,list(bits(B)),sum(hist.values()),best_size,max(hist),hist[max(hist)],
          max(s for s in hist if s<0),hist[max(s for s in hist if s<0)],flush=True)

audit_score()

# Complete the smaller complements in all cyclic orders using the same
# transfer as for d=6,7,8. A strict winner has a pair hole with >=3
# distinct witnesses; without a pair it has <=d*(d-1)+2<=2^d members.
# Three equal directed edges have at most one cycle (even for order 2).
# Their two row differences are independent. The ordered-gap vertex
# determinant is thus <=3*3^(d-3): bounds 3, 9 and 27 for d=3,4,5.
# The images of the three edges are still distinct. For d=1,2 no
# displacement can have >=3 edges. For d=0 the bound is immediate.
def local(n,D):
    pts = list(bits(D))
    d = len(pts)
    K = sorted({(x-y)%n for x in pts for y in pts})
    ks = set(K)
    blocks = [tuple(sorted(y for x in pts if (y := (x+t)%n) in ks))
              for t in range(n)]
    traces = sorted(set(blocks)-{()})
    at = {x:[i for i,T in enumerate(traces) if x in T] for x in K}
    order = K.copy()
    rng = Random(n + (D << 8))
    for trial in range(1,257):
        if trial>1:
            rng.shuffle(order)
        span = [{0} for _ in traces]
        cols = {}
        for x in order:
            bad = set().union(*(span[i] for i in at[x]))
            q = 1 << d
            start = 1 if trial==1 else rng.randrange(q)
            v = next(((start+j)%q for j in range(q) if (start+j)%q not in bad),None)
            if v is None:
                break
            cols[x] = v
            for i in at[x]:
                span[i].update([z ^ v for z in span[i]])
        else:
            checks = 0
            for T in blocks:
                sums = [0]
                for x in T:
                    sums += [z ^ cols[x] for z in sums]
                assert len(set(sums)) == (1 << len(T))
                checks += len(sums)-1
            return trial,checks,cols
    return 0,0,None

for d,limit in [(3,3),(4,9),(5,27)]:
    total = Counter()
    missed = []
    for n in range(d,limit+1):
        units = [a for a in range(1,n) if gcd(n,a)==1]
        seen = set()
        for pts in combinations(range(n),d):
            D = sum(1 << x for x in pts)
            if D in seen:
                continue
            orbit = {rotate(sum(1 << (a*x%n) for x in pts),t,n)
                     for a in units for t in range(n)}
            assert D in orbit and not (orbit & seen)
            seen.update(orbit)
            if max((D & rotate(D,t,n)).bit_count() for t in range(1,n)) < 3:
                total["low-overlap labelled"] += len(orbit)
                continue
            trial,checks,cols = local(n,D)
            if cols is None:
                missed.append((n,pts))
            else:
                total["XOR classes"] += 1
                total["XOR labelled"] += len(orbit)
                total["subset XOR checks"] += checks
        assert len(seen)==comb(n,d)
    assert total["XOR labelled"]+total["low-overlap labelled"]==comb(limit+1,d+1) if not missed else True
    print("d,model order limit,finite census,unresolved",d,limit,dict(total),missed,flush=True)

# Independently audit the d=8 sample against all literal translates and
# count the nonempty subset XORs, including repetitions across translates.
n,D = 108,[0,12,18,24,36,54,72,90]
V = [214,245,94,17,129,221,27,130,167,128,152,30,209,216,213,240,76,88]
K = sorted({(x-y)%n for x in D for y in D})
assert K==list(range(0,n,6))
cols = dict(zip(K,V))
hist = Counter()
for t in range(n):
    T = [cols[(x+t)%n] for x in D if (x+t)%n in cols]
    sums = [0]
    for v in T:
        sums += [z^v for z in sums]
    assert len(set(sums))==len(sums)==1 << len(T)
    hist[len(T)] += 1
print("d=8 literal sample: trace-size histogram,nonempty XOR checks",
      dict(hist),sum(c*((1 << j)-1) for j,c in hist.items()),flush=True)
```
