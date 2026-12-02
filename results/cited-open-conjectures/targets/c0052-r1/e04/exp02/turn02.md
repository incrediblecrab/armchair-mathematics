```python
from collections import defaultdict
from functools import cache, reduce
from itertools import product
from math import comb, factorial, gcd

# Only the suffix needs forest series, through order 4. Go to order 16
# once to check the closed initial-block formula at h=8 independently.
base = ((0, 0), (1, 0), (0, 1))
series = [[{v: 1}] for v in base]
for n in range(1, 17):
    for s, (l, r) in enumerate(((1, 2), (0, 2), (0, 1))):
        out = defaultdict(int)
        for j in range(n):
            for (a, b), v in series[l][j].items():
                for (c, d), w in series[r][n-1-j].items():
                    if a+b+c+d <= 16:
                        out[a+c, b+d] += v*w
        series[s].append(dict(out))

def initial(h):
    out = {}
    for k in range(1, 9):
        for a in range(k+1):
            b = k-a
            num = 2*h*comb(2*h-k, k-1)*comb(h+a, 2*a)*comb(h+b, 2*b)
            v, rem = divmod(num, (h+a)*(h+b))
            assert rem == 0
            if v:
                out[2*a, 2*b] = v
    return out

assert initial(8) == series[0][16]

@cache
def shifts(p, n):
    if not any(p):
        return {(0, 0): 1} if n == 0 else {}
    s = next(i for i in range(3) if p[i])
    lower = tuple(v-(i == s) for i, v in enumerate(p))
    out = defaultdict(int)
    for j in range(1, n-sum(lower)+1):
        for (c, d), w in shifts(lower, n-j).items():
            for (a, b), v in series[s][j].items():
                out[a+c-base[s][0], b+d-base[s][1]] += v*w
    return dict(out)

suffix = (3, 1, 4, 2)
ops = {r: [(p, shifts(p, r)) for p in product(range(r+1), repeat=3)
           if 1 <= sum(p) <= r] for r in suffix}
assert all(da+db >= 2*p[0] for terms in ops.values()
           for p, shifts_ in terms for da, db in shifts_)

@cache
def row(h):
    F, size = initial(h), 2*h+1
    for r in suffix:
        out = defaultdict(int)
        for (a, b), v in F.items():
            x = size-a-b
            for (i, j, k), terms in ops[r]:
                if i <= x and j <= a and k <= b:
                    m = v*comb(x, i)*comb(a, j)*comb(b, k)
                    for (da, db), w in terms.items():
                        if a+b+da+db <= 16:
                            out[a+da, b+db] += m*w
        size += r
        F = out
    assert size-16 == 2*(h-3)+1
    C = tuple(F.get((2*j, 16-2*j), 0) for j in range(9))
    assert C[0] > 0 and C == C[::-1]
    return C

def quartic(C):
    gamma = []
    for j in range(5):
        gamma.append(C[j]-sum(gamma[k]*comb(8-2*k, j-k) for k in range(j)))
    return tuple((-1)**j*v for j, v in enumerate(gamma))  # descending

print("h=8 ascending row:", row(8), flush=True)
print("h=8 descending Q:", quartic(row(8)), flush=True)
samples = [quartic(row(h)) for h in range(8, 42)]

# Integer polynomials in ascending order. No symbolic gcd, factorization,
# or rational-function arithmetic is needed to rule out collisions.
def trim(f):
    while f and not f[-1]:
        f.pop()
    return f

def lin(*terms):
    out = [0]*max((len(f) for m, f in terms), default=0)
    for m, f in terms:
        for i, v in enumerate(f):
            out[i] += m*v
    return trim(out)

def mul(*fs):
    out = [1]
    for f in fs:
        if not f:
            return []
        r = [0]*(len(out)+len(f)-1)
        for i, a in enumerate(out):
            for j, b in enumerate(f):
                r[i+j] += a*b
        out = r
    return out

def ev(f, z):
    v = 0
    for a in reversed(f):
        v = v*z+a
    return v

def translate(f, z):
    out = []
    for a in reversed(f):
        out = lin((1, mul(out, [z, 1])), (1, [a]))
    return out

scale = factorial(32)
def reconstruct(values):
    dif, basis, out = list(values[:33]), [1], []
    for j in range(33):
        out = lin((1, out), (dif[0]*(scale//factorial(j)), basis))
        basis = mul(basis, [-j, 1])
        dif = [b-a for a, b in zip(dif, dif[1:])]
    assert all(ev(out, z) == scale*v for z, v in enumerate(values))
    return out

raw = [reconstruct(values) for values in zip(*samples)]
content = reduce(gcd, (n for f in raw for n in f))
a,b,c,d,e = [[n//content for n in f] for f in raw]
I = lin((12,mul(a,e)), (-3,mul(b,d)), (1,mul(c,c)))
J = lin((72,mul(a,c,e)), (9,mul(b,c,d)), (-27,mul(a,d,d)),
        (-27,mul(b,b,e)), (-2,mul(c,c,c)))
D27 = lin((4,mul(I,I,I)), (-1,mul(J,J)))
assert D27 and all(v % 27 == 0 for v in D27)
D = [v//27 for v in D27]
print("coefficient degrees in u=h-8:", [len(f)-1 for f in raw], flush=True)

def variations(f):
    s = [v > 0 for v in f if v]
    return sum(a != b for a,b in zip(s,s[1:]))

def interval_variations(f, l, r):
    # Descartes on (l,r), via u=l+(r-l)*v/(1+v).
    g = translate(f,l)
    n = len(g)-1
    out = [0]*(n+1)
    for j, v in enumerate(g):
        v *= (r-l)**j
        for k in range(n-j+1):
            out[j+k] += v*comb(n-j,k)
    return variations(out)

probes = {0}
for name, f in (("leading",a), ("constant",e), ("discriminant",D)):
    # Keep common polynomial factors: any exceptional specialization of
    # such a factor is consequently included rather than cancelled.
    v = variations(f)
    zeros, buckets = set(), []
    if not f[0]:
        zeros.add(0)
    if v:
        B = 1
        while variations(translate(f,B)):
            B *= 2
        stack = [(0,B)]
        while stack:
            l,r = stack.pop()
            for z in (l,r):
                if ev(f,z) == 0:
                    zeros.add(z)
            w = interval_variations(f,l,r)
            if w and r-l == 1:
                buckets.append((l,r,w))
            elif w:
                m = (l+r)//2
                stack.extend(((l,m),(m,r)))
    for z in zeros:
        probes.update((max(0,z-1),z,z+1))
    for l,r,_ in buckets:
        probes.update((l,r))
    print(name, "degree", len(f)-1, "sign at 0", (f[0]>0)-(f[0]<0),
          "Descartes variations on u>0", v, "integer event zeros", sorted(zeros),
          "remaining open unit intervals (l,r,variation bound)", sorted(buckets),
          flush=True)

def primitive(f):
    g = reduce(gcd, f, 0)
    return [v//g for v in f] if g else []

def sturm(f):
    f = primitive(trim(list(f)))
    if not f:
        return None
    chain = [f]
    g = primitive([i*f[i] for i in range(1,len(f))])
    while g:
        chain.append(g)
        r = f
        while len(r) >= len(g):
            j = len(r)-len(g)
            # Positive scaling retains the Sturm signs.
            m = r[-1] if g[-1] > 0 else -r[-1]
            r = primitive(lin((abs(g[-1]),r),(-m,[0]*j+g)))
        f,g = g,[-v for v in r]
    sfdeg = len(chain[0])-len(chain[-1])
    V = tuple(variations(vals) for vals in (
        [p[-1]*(-1)**(len(p)-1) for p in chain],
        [p[0] for p in chain], [p[-1] for p in chain]))
    return sfdeg,V

for z in sorted(probes):
    h = z+8
    C = row(h)
    Q = quartic(C)
    assert [ev(p,z) for p in raw] == [scale*q for q in Q]
    sd,V = sturm(C)
    print("h", h, "Q (squarefree degree,V[-inf,0,+inf])", sturm(Q[::-1]),
          "row", (sd,V), flush=True)
    if V[0]-V[2] < sd:
        print("COUNTEREXAMPLE h, i, ascending row:", h,h-3,C, flush=True)
print("All integer-containing cells and exceptional integers covered.", flush=True)
```
