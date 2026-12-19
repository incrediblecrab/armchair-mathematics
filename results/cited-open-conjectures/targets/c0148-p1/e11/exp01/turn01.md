```python
from functools import lru_cache
from itertools import accumulate, combinations_with_replacement
from math import factorial, prod
from collections import Counter
from random import Random
from time import monotonic

start = monotonic()

def parts(n, hi=None):
    if n == 0:
        yield ()
        return
    for a in range(min(n, n if hi is None else hi), 0, -1):
        for x in parts(n-a, a):
            yield (a,) + x

def trim(x):
    return tuple(i for i in x if i)

def representative(v, d):
    return all(a-b <= d for a, b in zip(v, v[1:]+(0,)))

def dominates(v, w):
    s = 0
    for i, a in enumerate(w):
        s += (v[i] if i < len(v) else 0) - a
        if s < 0:
            return False
    return True

def hooks(v, d, r=None, b=None):
    return [d*(1+sum(a >= j for a in v[i+1:])) - (v[i]-j)
            for i in range(len(v) if r is None else r)
            for j in range(1, 1+(v[i] if b is None else b))]

def K(v, d):
    return d*sum(i*a for i, a in enumerate(v, 1))

def digits(value, B):
    Q = 1 << B
    ans = []
    while value:
        a = value % Q
        if 2*a >= Q:
            a -= Q
        ans.append(a)
        value = (value-a) >> B
    return ans

class Engine:
    # Integers are exact Kronecker evaluations at q=2^B, not floating-point samples.
    def __init__(self, v, d, B):
        self.v, self.d, self.B = v, d, B
        self.Q = Q = 1 << B
        self.shift = K(v, d)
        h = hooks(v, d)
        assert all(j > 0 for j in h)
        diag = (1 << (B*(self.shift-sum(h)))) * prod((Q**j-1)//(Q-1) for j in h)
        self.memo = {v: (diag, diag)}

    def coord(self, w):
        # Return shifted integral-form monomial and Schur coordinates, respectively.
        if w in self.memo:
            return self.memo[w]
        v, d, B, L = self.v, self.d, self.B, len(w)
        vp = v + (0,)*(L-len(v))
        cap = list(accumulate(a-b for a,b in zip(vp,w)))
        assert len(vp) == L and min(cap) >= 0 and cap[-1] == 0
        e0 = [w[i]+d*i for i in range(L)]
        den = sum((1 << (B*(vp[i]+d*i))) - (1 << (B*e0[i])) for i in range(L))
        assert den
        u, perm = [0]*L, [0]*L
        alt = rhs = 0
        def walk(i, used, excess, sign, moved):
            nonlocal alt, rhs
            if i == L:
                if not moved:
                    return
                p = trim(sorted(u, reverse=True))
                if not dominates(v, p):
                    return
                assert p != w
                a = sign * self.coord(p)[0]
                alt += a
                for k, j in enumerate(perm):
                    if k != j:
                        rhs += (a << (B*(u[k]+d*j))) - (a << (B*e0[k]))
                return
            for j in range(max(0, i-w[i]), min(L, i+cap[i]-excess+1)):
                if used & (1 << j):
                    continue
                u[i], perm[i] = w[i]+j-i, j
                sg = -sign if (used >> j).bit_count() & 1 else sign
                walk(i+1, used | (1 << j), excess+j-i, sg, moved or i != j)
        walk(0, 0, 0, 1, False)
        low = (den & -den).bit_length()-1
        assert (rhs & ((1 << low)-1)) == 0
        s, rem = divmod(rhs >> low, den >> low)
        assert rem == 0
        self.memo[w] = (s-alt, s)
        return self.memo[w]

def split_check(v, w, d, r, B, get):
    b = v[r-1]
    a, s = trim(x-b for x in v[:r]), trim(x-b for x in w[:r])
    beta, tau = v[r:], w[r:]
    h = hooks(v, d, r, b)
    Q = 1 << B
    power = K(v,d)-K(a,d)-K(beta,d)-sum(h)
    assert power >= 0
    wanted = ((get(a,d,B).coord(s)[1] * get(beta,d,B).coord(tau)[1]) << (B*power))
    wanted *= prod((Q**j-1)//(Q-1) for j in h)
    assert get(v,d,B).coord(w)[1] == wanted, (v,w,d,r)
    return (a != s and beta != tau)

small = lru_cache(None)(Engine)
checks = both = 0
for n in range(1,9):
    pp = list(parts(n))
    for d in range(1,5):
        for v in pp:
            if not representative(v,d):
                continue
            for w in pp:
                if w == v or not dominates(v,w):
                    continue
                for r in range(1,len(v)+1):
                    if sum(v[:r]) == sum(w[:r]):
                        both += split_check(v,w,d,r,128,small)
                        checks += 1
print("off-diagonal split checks through n=8:", checks, "with both subcoordinates off-diagonal:", both)

# Independent generic input: Haglund-Wilson (33).
for d in (2,3,4):
    v, w, B = (3,1), (2,2), 128
    Q = 1 << B
    bracket = lambda j: (Q**j-1)//(Q-1)
    expected = Q**(K(v,d)+2-5*d)*bracket(d)**2*bracket(d+1)*bracket(2*d-2)
    assert small(v,d,B).coord(w)[1] == expected
v, w, B = (6,5,4,3,2,1,1,1), (5,5,4,3,2,2,1,1), 256
Q = 1 << B
expected = Q**(K(v,1)-40)*(1+Q)**3*(1+Q+Q**2)**6
expected *= sum(c*Q**i for i,c in enumerate((1,15,65,106,65,15,1)))
assert small(v,1,B).coord(w)[1] == expected
split_check(v,w,1,6,B,small)
print("generic (33) specializations and supplied n=23 benchmark, including its r=6 split: passed", flush=True)
small.cache_clear()

def targets(v, L, extra):
    # All proper prefix deficits are 1 plus a weak composition of 'extra'.
    vp = v+(0,)*(L-len(v))
    for inc in combinations_with_replacement(range(1,L), extra):
        h = [0]+[1]*(L-1)+[0]
        for j in inc:
            h[j] += 1
        w = tuple(vp[i]+h[i]-h[i+1] for i in range(L))
        if w[-1] > 0 and all(a >= b for a,b in zip(w,w[1:])):
            yield w

def describe(v,w,d,c,shift):
    lo = next(i for i,a in enumerate(c) if a)
    p = c[lo:]
    factors = []
    for h in range(max(v[0],d*len(v)),1,-1):
        while len(p) >= h:
            a = p[:]
            quotient = []
            for i in range(len(a)-h+1):
                z = a[i]
                quotient.append(z)
                for j in range(1,h):
                    a[i+j] -= z
            if any(a[len(quotient):]):
                break
            factors.append(h)
            p = quotient
    return (v,w,d,lo-shift,sorted(Counter(factors).items()),p)

rng = Random(147391)
groups = {}
for n in range(23,31):
    pp = [v for v in parts(n) if v[0]>=5 and 6<=len(v)<=8]
    for d in range(1,5):
        vs = [v for v in pp if representative(v,d)]
        rng.shuffle(vs)
        groups[n,d] = vs

def search():
    counts, sources, distances, lengths, zeros = Counter(), Counter(), Counter(), Counter(), Counter()
    seen_example = set()
    states = 0
    for sweep in range(24):
        for (n,d), pool in groups.items():
            if monotonic()-start > 248:
                return counts,sources,distances,lengths,zeros,states
            while pool:
                v = pool.pop()
                m = len(v)
                ws = []
                for L,extra in ((m+1,0),(m+1,1+sweep%4),(m+2,2+sweep%3)):
                    eligible = list(targets(v,L,extra))
                    if eligible:
                        ws.append(rng.choice(eligible))
                if ws:
                    break
            else:
                continue
            L = max(map(len,ws))
            # (13): <= n! fillings per content. Each normalized bottom factor
            # has l1 norm d, all others <= max(d*m, v[0]). Alternant costs <= L!.
            bound = factorial(L)*min(factorial(n),L**n)*d**m*max(d*m,v[0])**(n-m)
            B = bound.bit_length()+2
            E = Engine(v,d,B)
            sources[n,d] += 1
            for w in ws:
                s = E.coord(w)[1]
                c = digits(s,B)
                if c and min(c)<0:
                    i = next(i for i,a in enumerate(c) if a<0)
                    print("CANDIDATE for independent generic verification:", v,w,d,i-E.shift,c[i],flush=True)
                    return counts,sources,distances,lengths,zeros,states
                counts[n,d] += 1
                zeros[d] += not c
                dist = sum(i*a for i,a in enumerate(w))-sum(i*a for i,a in enumerate(v))
                distances[dist] += 1
                lengths[len(w)] += 1
                if c and d not in seen_example and (d==1 or d==4):
                    print("example (nu,lambda,d,q exponent,[h] multiplicities,residual low-to-high):",
                          describe(v,w,d,c,E.shift),flush=True)
                    seen_example.add(d)
            states += len(E.memo)
        if sweep == 0:
            print("first sweep complete; seconds:",round(monotonic()-start,1),flush=True)
    return counts,sources,distances,lengths,zeros,states

counts,sources,distances,lengths,zeros,states = search()
for n in range(23,31):
    print(n, "sources/coordinates at d=1,2,3,4:", [(sources[n,d],counts[n,d]) for d in range(1,5)])
print("total tested:",sum(counts.values()),"zero counts:",dict(zeros),"recurrence states:",states)
print("dominance distances:",sorted(distances.items()),"Schur lengths:",sorted(lengths.items()))
print("seconds:",round(monotonic()-start,1))
```
