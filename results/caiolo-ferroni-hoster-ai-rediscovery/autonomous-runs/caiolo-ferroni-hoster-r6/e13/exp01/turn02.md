```python
from collections import Counter
from itertools import combinations, permutations
from math import comb, factorial
import sympy as sp

patterns = ((3,), (2,1), (1,2), (1,1,1))

def bits(a):
    while a:
        b = a & -a
        yield b
        a ^= b

def multiplicities(cols, binary):
    n = len(cols)
    E = (1 << n) - 1
    s = n - 3
    q = []
    for a in range(E+1):
        vs = {cols[b.bit_length()-1] for b in bits(a)} - {0}
        if binary:
            span = {0}
            for v in vs:
                span |= {w ^ v for w in span}
            q.append(len(span).bit_length()-1)
        else:
            q.append(min(3, len(vs)))
    assert q[E] == 3 and all(q[E ^ b] == 3 for b in bits(E))
    N = [a.bit_count() + q[E ^ a] - 3 for a in range(E+1)]
    flats = [[] for _ in range(s+1)]
    cl = []
    for a in range(E+1):
        if all(N[a | b] > N[a] for b in bits(E ^ a)):
            flats[N[a]].append(a)
        cl.append(a | sum(b for b in bits(E ^ a) if q[a | b] == q[a]))
    covers = {a: [b for b in flats[i+1] if a & b == a]
              for i in range(s) for a in flats[i]}
    actual, predicted = Counter(), Counter()
    def direct(a, i, jumps, h):
        if i == s:
            actual[jumps, h] += 1
            return
        for b in covers[a]:
            hi, lo = cl[E ^ a], cl[E ^ b]
            C = a ^ b
            assert C.bit_count() == 1 + q[hi] - q[lo]
            direct(b, i+1, jumps + (((hi,lo,C),) if hi != lo else ()),
                   h + ((i+1,) if hi != lo else ()))
    direct(0, 0, (), ())
    qflats = sorted(set(cl))
    def formula(hi, jumps, extras):
        if hi == cl[0]:
            for h in combinations(range(1,s+1), len(jumps)):
                ways, used = factorial(hi.bit_count()), 0
                for j, (pos,e) in enumerate(zip(h,extras), 1):
                    slots = pos-j-used
                    if slots < e:
                        ways = 0
                        break
                    ways *= comb(slots,e)*factorial(e)
                    used += e
                if ways:
                    predicted[jumps,h] = ways
            return
        for lo in qflats:
            if lo == hi or lo & hi != lo:
                continue
            d = q[hi]-q[lo]
            for cc in combinations(bits(hi ^ lo), d+1):
                C = sum(cc)
                if all(q[lo | (C ^ b)] == q[hi] for b in cc):
                    formula(lo, jumps+((hi,lo,C),),
                            extras+((hi ^ lo).bit_count()-d-1,))
    formula(E, (), ())
    assert actual == predicted, (cols, actual-predicted, predicted-actual)
    hist = Counter()
    for (js,h),v in actual.items():
        hist[tuple(q[hi]-q[lo] for hi,lo,C in js)] += v
    return len(actual), hist

cases = [
    ((1,2,3,4,5,6,7),True),
    ((0,1,2,3,4,5,6,7),True),
    ((0,1,1,2,2,4,4,4),True),
    ((1,1,2,2,3,4,5,6,7),True),
    ((1,2,3,4,5,6,7),False),
    ((0,1,1,2,2,3,4,5),False),
    ((1,1,2,2,3,3,4,5,6),False)
]
mc, mh = 0, Counter()
for cols,binary in cases:
    c,h = multiplicities(cols,binary)
    mc += c
    mh.update(h)
assert set(mh) == set(patterns)
print("multiplicity matches:",len(cases),"lattices,",mc,"distinct circuit/position keys;",
      "chain totals",dict(mh),flush=True)

# Coefficient packing has no carries: even a grouped prefix counts at most
# (p+1)*p!*number_of_shapes labeled permutations, in each degree.
def profile(s, ds, h, width):
    a = [1]*s
    for i,d in zip(h,ds):
        a[i-1] += d
    n = a[0]
    D, A = [1], [0]
    for b in a[1:]:
        n += b
        tail = sum(D)+sum(A)
        left = 0
        nd, na = [], []
        for j in range(1,n-b+2):
            c = comb(n-j,b-1)
            nd.append(c*tail)
            na.append((c*left) << width)
            if j <= len(D):
                left += D[j-1]
                tail -= D[j-1]+A[j-1]
        D,A = nd,na
    bymin = [d+a for d,a in zip(D,A)]
    v, running, prefixes = sum(bymin), 0, []
    for t in range(n+1):
        running += v
        prefixes.append(running)
        if t < len(bymin):
            v -= bymin[t]
    return prefixes

# Independent permutation check: layer minima and the first external label.
s, ds, h, width = 4, (1,2), (2,4), 40
test = [0]*8
for w in permutations(range(1,8)):
    m = (w[0], min(w[1:3]), w[3], min(w[4:]))
    asc = [i for i in range(3) if m[i] < m[i+1]]
    if any(v == u+1 for u,v in zip(asc,asc[1:])):
        continue
    for t in range(m[-1]):
        test[t] += 1 << (width*len(asc))
for t in range(1,8):
    test[t] += test[t-1]
assert test == [12*v for v in profile(s,ds,h,width)]

z = sp.Symbol("z")
def sepdata(r,prec=85):
    n,d = r-2,(r-1)//2
    f = [1]+[0]*n
    A = [1]
    for j in range(1,n+1):
        A = [((k+1)*A[k] if k<len(A) else 0)
             + ((j-k)*A[k-1] if k else 0) for k in range(j)]
        c = comb(n,j)
        for k,v in enumerate(A):
            f[k+1] += c*v
    g = []
    for k in range(n//2+1):
        g.append(f[k]-sum(c*comb(n-2*i,k-i) for i,c in enumerate(g)))
    P = sp.Poly.from_list([(-1)**k*g[k] for k in reversed(range(len(g)))],z)
    Q = 1 << prec
    iv = P.intervals(eps=sp.Rational(1,4*Q))
    assert len(iv)==P.degree() and all(m==1 and a>0 for (a,b),m in iv)
    intervals, weights = [], []
    for j,((a,b),_) in enumerate(iv[:d-1],1):
        l,u = int(sp.floor(a*Q)),int(sp.ceiling(b*Q))
        intervals.append((l,u,Q))
        weights.append([((-1)**(j+k))*(l if (j+k)%2==0 else u)**k*Q**(d-k)
                        for k in range(d+1)])
    return intervals,weights

def ranktest(r):
    s,p,d = r-1,r+2,(r-1)//2
    width = ((p+1)*factorial(p)*(s+1)**3).bit_length()+1
    mask = (1 << width)-1
    iv,W = sepdata(r)
    tests, groups = 0,0
    for ds in patterns:
        keys = list(combinations(range(1,s+1),len(ds)))
        table = {h:profile(s,ds,h,width) for h in keys}
        # Sum the first coordinate first: later coordinates are still fixed,
        # so the strict-order simplex needs no rectangular zero padding.
        for i in range(len(ds)):
            for h in reversed(keys):
                k = h[:i]+(h[i]+1,)+h[i+1:]
                if k in table:
                    table[h] = list(map(int.__add__,table[h],table[k]))
        for h,row in table.items():
            groups += 1
            for t,enc in enumerate(row):
                c = [(enc >> (width*k)) & mask for k in range(d+1)]
                assert enc >> (width*(d+1)) == 0 and c[0] and c[d]
                for j,w in enumerate(W,1):
                    tests += 1
                    if sum(v*b for v,b in zip(c,w)) <= 0:
                        l,u,Q = iv[j-1]
                        upper = sum(v*(-1)**(j+k)*(u if (j+k)%2==0 else l)**k*Q**(d-k)
                                    for k,v in enumerate(c))
                        return ("WRONG" if upper<0 else "needs refinement",
                                r,ds,h,t,j,c,iv[j-1])
    return ("pass",r,groups,groups*(p+1),tests)

for r in range(5,21):
    ans = ranktest(r)
    print(ans,flush=True)
    if ans[0] != "pass":
        break
```
