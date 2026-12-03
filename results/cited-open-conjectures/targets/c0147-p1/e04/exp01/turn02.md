```python
from collections import Counter, defaultdict
from functools import cache
from math import comb, factorial, prod
from time import monotonic

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((j,) + b for j in range(min(n, cap), 0, -1)
                 for b in parts(n-j, j))

@cache
def dominates(a, b):
    return all(sum(a[:i]) >= sum(b[:i]) for i in range(1, len(b)+1))

@cache
def predecessors(a, h):
    lower = a[1:] + (0,)
    out = []
    for b in parts(sum(a)-h, a[0]):
        if len(b) > len(a):
            continue
        padded = b + (0,)*(len(a)-len(b))
        if all(lo <= x <= hi for lo, x, hi in zip(lower, padded, a)):
            out.append(b)
    return tuple(out)

@cache
def cells(a):
    return tuple((u-j, sum(v >= j for v in a[i+1:]))
                 for i,u in enumerate(a) for j in range(1,u+1))

@cache
def strip_factors(a, b, k):
    f = Counter()
    for i, v in enumerate(b):
        if a[i] == v:
            continue
        for j in range(1, v+1):
            leg = sum(w >= j for w in b[i+1:])
            if sum(w >= j for w in a[i+1:]) != leg:
                continue
            u, w = v-j, a[i]-j
            f[u+k*(leg+1)] += 1
            f[w+1+k*leg] += 1
            f[u+1+k*leg] -= 1
            f[w+k*(leg+1)] -= 1
    return tuple((e,c) for e,c in f.items() if c)

@cache
def power_monomial(rho, a):
    if not rho:
        return int(not a)
    h = rho[0]
    return sum(power_monomial(rho[1:], tuple(sorted(
                   (v for v in a[:i]+(u-h,)+a[i+1:] if v), reverse=True)))
               for i,u in enumerate(a) if u >= h)

L = 19
def beads(a):
    return sum(1 << (L-1-i+u) for i,u in enumerate(a+(0,)*(L-len(a))))

@cache
def power_schur(rho):
    if not rho:
        return {beads(()): 1}
    h = rho[0]
    out = defaultdict(int)
    between = (1 << (h-1))-1
    for bits, c in power_schur(rho[1:]).items():
        movable = bits & ~(bits >> h)
        while movable:
            bit = movable & -movable
            movable -= bit
            odd = ((bits >> bit.bit_length()) & between).bit_count() & 1
            out[bits ^ bit ^ (bit << h)] += -c if odd else c
    return {b:c for b,c in out.items() if c}

check5 = (4,4,3,1,1)

@cache
def setup(r):
    mu = (r,4,2,1)
    n = sum(mu)
    shapes = parts(n,n)
    sources = sorted(a for a in shapes if len(a)<=4 and dominates(a,mu))
    assert sources[0] == mu
    targets = [a for a in shapes if len(a)>=6 and dominates(mu,a)]
    outputs = targets+[mu]+([check5] if r==6 else [])
    index = {beads(a):i for i,a in enumerate(outputs)}
    classes = []
    for rho in shapes:
        char = [(index[b],c) for b,c in power_schur(rho).items() if b in index]
        if not char:
            continue
        src = [(i,v) for i,a in enumerate(sources)
               if (v := power_monomial(rho,a))]
        if not src:
            continue
        z = prod(h**m*factorial(m) for h,m in Counter(rho).items())
        classes.append((rho, factorial(n)//z, src, char))
    return sources, targets, outputs, classes

def scan(r,k):
    mu = (r,4,2,1)
    n = sum(mu)
    sources, targets, outputs, classes = setup(r)
    D = sum(a+k*(l+1)-1 for a,l in cells(mu))
    full = (r,k) == (6,2)
    M = D if full else D//2
    nf = factorial(n)
    # From (2.5), the integral numerator for a fixed monomial has
    # absolute coefficient sum <= 2^n n!. The Schur alternant adds
    # at most n! such terms, and Frobenius below scales by another n!.
    bound = (1<<n)*nf**3*comb(M+n-1,n-1)
    w = bound.bit_length()+2
    B = 1 << w
    bits = w*(M+1)
    mask = (1<<bits)-1

    def qnum(e):
        return ((1<<(w*e))-1)//(B-1)

    @cache
    def monic(a, content):
        if a == content:
            return 1
        if not content or not dominates(a,content):
            return 0
        total = 0
        for b in predecessors(a,content[-1]):
            x = monic(b,content[:-1])
            if not x:
                continue
            for e,c in strip_factors(a,b,k):
                s = w*e
                for _ in range(abs(c)):
                    if c > 0:
                        x = (x-(x<<s)) & mask
                    else:
                        t = s
                        while t < bits:
                            x = (x+(x<<t)) & mask
                            t *= 2
            total += x
        return total & mask

    weights = []
    for i,a in enumerate(sources):
        if i == 0:
            x = prod(qnum(u+1+k*l) for u,l in cells(mu))
        else:
            x = -sum(weights[j]*monic(a,b) for j,b in enumerate(sources[:i])
                     if dominates(a,b))
        weights.append(x & mask)
    monic.cache_clear()

    accum = [0]*len(outputs)
    for rho, class_size, src, char in classes:
        x = sum(c*weights[i] for i,c in src) & mask
        for h in rho:
            x = sum(x << (w*h*j) for j in range(k)) & mask
        x = (class_size*x) & mask
        for i,c in char:
            accum[i] += c*x

    def decode(x):
        x &= mask
        row = []
        for _ in range(M+1):
            v = x & (B-1)
            if v >= B//2:
                v -= B
            x = (x-v)>>w
            assert v % nf == 0 and abs(v)<=bound
            row.append(v//nf)
        if full:
            assert row == row[::-1]
            return row
        return row + (row[::-1] if D%2 else row[:-1][::-1])

    diag = prod(qnum(a+k*(l+1)) for a,l in cells(mu))
    assert (accum[len(targets)]-nf*diag) & mask == 0
    if full:
        ref = decode(accum[-1])
        support = [i for i,v in enumerate(ref) if v]
        assert (support[0],support[-1],ref[2]) == (2,55,1)
        print("FIVE-ROW",check5,"D",D,"through midpoint",ref[:D//2+1],flush=True)

    positives = zeros = negatives = null = forced = gaps = dips = 0
    lengths = Counter()
    hits = []
    for a,x in zip(targets,accum):
        row = decode(x)
        pos = sum(v>0 for v in row)
        neg = sum(v<0 for v in row)
        positives += pos
        negatives += neg
        zeros += len(row)-pos-neg
        support = [i for i,v in enumerate(row) if v]
        impossible = any(sum(a[:k*j])<sum(mu[:j]) for j in range(1,5))
        if impossible:
            assert not support
            forced += 1
        if not support:
            null += 1
        else:
            lengths[len(a)] += 1
            gaps += int(len(support) != support[-1]-support[0]+1)
            dips += int(any(row[i]<row[i-1] for i in range(1,D//2+1)))
            if r==6 and a==(4,4,2,1,1,1):
                print("SIX-ROW",r,k,a,"support",support[0],support[-1],
                      "first five",row[support[0]:support[0]+5],
                      "midpoint",row[D//2],"at one",sum(row),flush=True)
        if neg:
            hits.extend((mu,a,k,i,v) for i,v in enumerate(row) if v<0)
    counts = [len(targets),null,forced,positives,zeros,negatives,gaps,dips]
    print("SCAN",r,k,"D",D,"counts",counts,
          "nonzero by length",sorted(lengths.items()),flush=True)
    return counts, hits

start = monotonic()
totals = [0]*8
for k in range(2,7):
    kt = [0]*8
    for r in range(6,13):
        counts, hits = scan(r,k)
        kt = [a+b for a,b in zip(kt,counts)]
        if hits:
            print("NEGATIVE",hits[:10],flush=True)
            break
    totals = [a+b for a,b in zip(totals,kt)]
    print("K-TOTAL",k,kt,"seconds",round(monotonic()-start,1),flush=True)
    if hits:
        break
print("TOTAL targets/null/forced/positive/zero/negative/gaps/dips",totals,flush=True)
```
