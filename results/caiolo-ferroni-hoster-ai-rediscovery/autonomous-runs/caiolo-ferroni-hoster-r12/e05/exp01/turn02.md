```python
from math import factorial
from fractions import Fraction
from time import monotonic
from itertools import groupby

N = 128
start = monotonic()
L = 8 * ((factorial(N).bit_length() + 7) // 8)
rows = [[] for _ in range(N + 1)]

# Average the paper's minimum-label EL expansion over all n! orders.
# B[k], D[k] count valid suffix labelings by the rank k+1 of the first
# block minimum, with either first comparison, or a first descent, respectively.
# The variable counts ascents. Packing coefficients is exact: each is <= N!.
def single(b):
    return [factorial(b)] + [0]*(b-1), [0]*b

def prepend(b, state):
    B, D = state
    m = len(B)
    below, above = 0, sum(D)
    BB, DD = [], []
    for k in range(m+1):
        # The new minimum is inserted after k old labels. For a block of
        # two, choose its first element and insert the second somewhere later.
        w = 1 if b == 1 else 2*(m+1-k)
        DD.append(w*below)
        BB.append(w*(below + (above << L)))
        if k < m:
            below += B[k]
            above -= D[k]
    return BB + [0]*(b-1), DD + [0]*(b-1)

def store_prefixes(state):
    for n in range(len(state[0]), N+1):
        rows[n].append(sum(state[0]))
        if n < N:
            state = prepend(1, state)

store_prefixes(single(4))
tail = single(3)
for j in range(N-4):
    store_prefixes(prepend(2, tail))
    if j < N-5:
        tail = prepend(1, tail)

def unpack(p, d):
    size = L//8
    raw = p.to_bytes(size*(d+1), 'little')
    return tuple(int.from_bytes(raw[i:i+size], 'little') for i in range(0,len(raw),size))

def sign(g, t):
    # Sign at -t; t is nonnegative and dyadic.
    u = t.numerator
    s = t.denominator.bit_length()-1
    z = g[-1]
    shift = 0
    for c in reversed(g[:-1]):
        shift += s
        z = (c << shift) - u*z
    return (z > 0) - (z < 0)

def mesh(n, width):
    for e in range(-n-6, 2*n.bit_length()+6):
        for m in range(width, 2*width):
            yield Fraction(m << max(e,0), width << max(-e,0))

def isolate(q, n):
    d = len(q)-1
    if not d:
        return []
    for width in (1, 4, 16, 64):
        out = []
        prev, s = Fraction(0), 1
        for t in mesh(n, width):
            v = sign(q,t)
            if not v:
                continue
            if v != s:
                a, b = prev, t
                for _ in range(15):
                    c = (a+b)/2
                    h = sign(q,c)
                    if h == 0:
                        a = b = c
                        break
                    if h == s:
                        a = c
                    else:
                        b = c
                out.append((a,b))
                if len(out) == d:
                    return out
            prev, s = t, v
    raise ArithmeticError(("Eulerian root isolation", n))

def grid_certificate(R, n):
    d = len(R[0])-1
    if d <= 1:
        return []
    for width in (1,4,16,64):
        cuts = []
        want = -1
        for t in mesh(n, width):
            if all(sign(g,t) == want for g in R):
                cuts.append(t)
                want *= -1
                if len(cuts) == d-1:
                    return cuts
    return None

# Test a specific common interlacer, gamma(A_{r-2}), before using a free grid.
# Opposite signs on successive root boxes leave exactly one profile root
# in each gap; hence no profile root can lie inside an interlacer root box.
Euler = {1:(1,)}
for m in range(1,N):
    old = Euler[m]
    Euler[m+1] = tuple((i+1)*(old[i] if i<len(old) else 0)
                       + ((2*(m-1)-4*(i-1))*old[i-1] if i else 0)
                       for i in range(m//2+1))

canonical, free, missed = [], [], []
count = 0
for n in range(6,N+1):
    d = (n-4)//2
    R = [unpack(p,d) for p in rows[n]]
    assert len(R) == n-3
    assert all(min(g)>0 and sum(g)<=factorial(n) for g in R)
    if n == 12:
        from math import comb
        sizes = [6,4,3,3,3,3,3]
        f4 = comb(n,4)-sum(comb(s,4)+(n-s)*comb(s,3) for s in sizes)
        weights = [factorial(n-4)*f4]
        for k in range(3,n-1):
            weights.append(factorial(n-k-2)*(factorial(k)//6)
                           *sum(comb(s,k)*comb(n-s,2) for s in sizes))
        assert tuple(sum(w*g[i] for w,g in zip(weights,R)) for i in range(d+1)) == tuple(
            factorial(n)*c for c in (136,49918,939016,2308202,455404))
    R = [R[0],R[-1],*R[1:-1]]
    boxes = isolate(Euler[n-5], n)
    assert len(boxes) == d-1
    if all(all(sign(g,a)==(-1)**i and (a==b or sign(g,b)==(-1)**i) for g in R)
           for i,(a,b) in enumerate(boxes,1)):
        canonical.append(n)
        count += len(R)
    else:
        cuts = grid_certificate(R,n)
        if cuts is None:
            missed.append(n)
        else:
            free.append(n)
            count += len(R)
    if n % 16 == 0:
        print("through n", n, "certified profiles", count, "canonical ranks", len(canonical),
              "free-grid ranks", len(free), "missed", missed, "seconds", round(monotonic()-start),
              flush=True)
    if monotonic()-start > 248:
        break

def ranges(ns):
    out = []
    for _,grp in groupby(enumerate(ns), lambda p:p[1]-p[0]):
        g = [j for i,j in grp]
        out.append((g[0],g[-1]))
    return out

print("canonical Eulerian interlacer n-ranges:", ranges(canonical))
print("other common separators n-ranges:", ranges(free))
print("no certificate n-ranges:", ranges(missed))
print("total certified profiles:", count, "last n:",n, flush=True)
```
