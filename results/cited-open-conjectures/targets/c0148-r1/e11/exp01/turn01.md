```python
from itertools import product
from math import comb, prod
from time import monotonic
from sympy import ZZ
from sympy.polys.fields import field

def partitions(n, cap):
    if n == 0:
        yield ()
    else:
        for a in range(min(n, cap), 0, -1):
            for tail in partitions(n-a, a):
                yield (a,) + tail

def transpose(rho):
    return tuple(sum(a >= j for a in rho) for j in range(1, rho[0]+1))

def extraction_weights(m):
    # D_j=q^(mj) A_j. Back substitution gives C=sum_j w_j [z^j]H.
    r, n = m+1, 3*(m+1)
    F, q = field("q", ZZ)
    f = [1-q**h for h in range(n+2)]
    g = [F.one]
    for d in range(1, m+1):
        g.append(g[-1]*f[m-d+1]/f[d])
    g.append(F.zero)
    fact = prod(f[h]/f[1] for h in range(1, r+1))
    u = [F.zero]*(r+1)
    # Cell exponents arm+1-m*leg are 1..r twice and 2..r+1.
    u[r] = fact**3 * f[r+1]/f[1]
    for i in range(r-1, -1, -1):
        for j in range(i+1, r+1):
            d = j-i
            L = (-1)**d * q**comb(d, 2) * g[d]
            for h in range(n-i-j, n-2*i):
                assert h > m
                L *= f[h+1]/f[h-m]
            u[i] -= L*u[j]
    w = [q**(m*i)*v for i, v in enumerate(u)]
    den = F.ring.one
    for v in w:
        den = den.lcm(v.denom)
    def dense(p):
        return [int(p.get((j,), 0)) for j in range(int(p.degree())+1)] if p else []
    return [dense(v.numer*den.exquo(v.denom)) for v in w], dense(den)

def exact_quotient(a, b):
    if not a:
        return []
    if b == [1]:
        return a
    assert len(a) >= len(b)
    result = [0]*(len(a)-len(b)+1)
    terms = [(i, c) for i, c in enumerate(b[:-1]) if c]
    for j in range(len(result)-1, -1, -1):
        v, rem = divmod(a.pop(), b[-1])
        assert rem == 0
        result[j] = v
        if v:
            for i, c in terms:
                a[j+i] -= v*c
    assert not any(a)
    return result

def run(m):
    start_time = monotonic()
    r, n = m+1, 3*(m+1)
    M = 4*r*m + comb(2*r, 2) + comb(r, 2) - n
    weights, den = extraction_weights(m)

    # Every H_j has nonnegative coefficients with sum <= (2m)^n by SSYT.
    # This bounds each signed coefficient of the entire common numerator.
    bound = (2*m)**n * sum(abs(c) for w in weights for c in w)
    bits = 8*((bound.bit_length()+2+7)//8)
    Q = 1 << bits
    mask = Q-1
    def encode(p):
        return sum(c << (bits*i) for i, c in enumerate(p) if c)
    def decode(v):
        p = []
        while v:
            c = v & mask
            if c > Q//2:
                c -= Q
            assert abs(c) <= bound
            p.append(c)
            v = (v-c) >> bits
        return p

    # Work with rho=lambda'. Only sizes n-r..n can occur before or
    # during the addition of up to r boxes from the z alphabet.
    shapes, begin = [], {}
    for size in range(n-r, n+1):
        begin[size] = len(shapes)
        shapes.extend(p for p in partitions(size, size) if len(p) <= 2*r)
    N = len(shapes)
    idx = {p:i for i, p in enumerate(shapes)}
    sizes = [sum(p) for p in shapes]
    preds = [[] for _ in shapes]
    ps = [0]*N

    # Principal specialization via the hook-content formula. Cancel its
    # quotient into cyclotomic factors before evaluating at the integer Q.
    U = n+m
    cycl = [0]*(U+1)
    for h in range(1, U+1):
        cycl[h] = ((1 << (bits*h))-1)//prod(
            cycl[d] for d in range(1, h) if h % d == 0)
    for v, p in enumerate(shapes):
        if len(p) <= m:
            col = transpose(p)
            mult = [0]*(U+1)
            for i, row in enumerate(p):
                for j in range(row):
                    mult[m+j-i] += 1
                    mult[row-j+col[j]-i-1] -= 1
            base = 1
            for d in range(2, U+1):
                e = sum(mult[d::d])
                assert e >= 0
                if e:
                    base *= cycl[d]**e
            ps[v] = base << (bits*sum(i*a for i, a in enumerate(p)))
        if sizes[v] > n-r and len(p) <= 2*m:
            for t in product(*(range(lo, hi+1)
                               for hi, lo in zip(p, p[1:]+(0,)))):
                t = t if t[-1] else t[:-1]
                k = idx.get(t)
                if k is not None and k != v:
                    preds[v].append((sizes[v]-sizes[k], k))
            preds[v].sort()

    # Dominance below a two-row source requires only lambda_1 <= 2r.
    # rho_1 >= 4 is exactly the requested target-length restriction.
    targets = [i for i in range(begin[n], N) if shapes[i][0] >= 4]
    nums = {i:0 for i in targets}
    for j, w in enumerate(weights):
        if not w:
            continue
        s = n-j
        old = [0]*N
        end = begin.get(s+1, N)
        old[begin[s]:end] = ps[begin[s]:end]
        if j:
            for a in range(m):
                new = old.copy()
                indices = targets if a == m-1 else range(end, N)
                for v in indices:
                    if len(shapes[v]) > m+a+1:
                        continue
                    val = old[v]
                    for d, k in preds[v]:
                        if d > sizes[v]-s:
                            break
                        if old[k]:
                            val += old[k] << (bits*a*d)
                    new[v] = val
                old = new
        W = encode(w)
        for v in targets:
            if old[v]:
                nums[v] += W*old[v]

    nz = positive = negative = gapped = 0
    sample = witness = None
    peak = 0
    for v in targets:
        p = exact_quotient(decode(nums[v]), den)
        if not p:
            continue
        lo = next(i for i, c in enumerate(p) if c)
        hi = len(p)-1
        assert lo+hi == M and p[lo:] == p[lo:][::-1]
        lam = transpose(shapes[v])
        nz += 1
        positive += sum(c > 0 for c in p)
        negative += sum(c < 0 for c in p)
        gapped += int(0 in p[lo:])
        peak = max(peak, max(p))
        if min(p) < 0 and witness is None:
            d = next(i for i, c in enumerate(p) if c < 0)
            witness = ((2*r, r), -m, lam, d, p[d])
        if sample is None or lam > sample[0]:
            sample = (lam, lo, hi, p[lo:lo+3], sum(p))
    print(dict(m=m, mu=(2*r,r), M=M, targets=len(targets),
               nonzero=nz, identically_zero=len(targets)-nz,
               positive=positive, negative=negative,
               zero=len(targets)*(M+1)-positive-negative,
               gapped=gapped, largest_scalar=peak,
               lexmax_sample_lambda_lo_hi_first3_C_at_1=sample,
               candidate=witness, seconds=round(monotonic()-start_time,2)),
          flush=True)
    return witness

for m in range(4, 9):
    if run(m) is not None:
        break
```
