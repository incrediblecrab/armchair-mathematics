```python
from collections import Counter
from functools import cache
from hashlib import sha256
from math import comb, gcd
from time import monotonic

start = monotonic()

@cache
def states(n):
    m, e = divmod(n, 2)
    return tuple((2*i + 1-e, 2*j + e, 2*(m-i-j) + e)
                 for i in range(m+1) for j in range(m-i+1))

@cache
def column(b, h):
    return comb(b+h, h), (comb(b+h-1, h-1) if h else 0)

@cache
def transition(n, r):
    dest = {b:k for k,b in enumerate(states(n+r))}
    rows = [[] for _ in dest]
    extensions = (n+1)*comb(n+2*r, r)//(n+r+1)
    for k, a in enumerate(states(n)):
        total = 0
        for h in range(r+1):
            for j in range(r-h+1):
                l = r-h-j
                b = (a[0]+r-2*h, a[1]+r-2*j, a[2]+r-2*l)
                if min(b) < 0:
                    continue
                A, X = column(b[0], h)
                B, Y = column(b[1], j)
                C, Z = column(b[2], l)
                w = A*B*C - A*Y*Z - B*X*Z - C*X*Y - 2*X*Y*Z
                assert w >= 0
                if w:
                    rows[dest[b]].append((k, w))
                    total += w
        assert total == extensions
    return rows

def insert(f, n, r):
    return [sum(f[k]*w for k,w in row) for row in transition(n,r)]

assert insert(insert([1],0,2),2,2) == [1,10,1,3,3,0]

words = []
def visit(f, n, word):
    if n == 70:
        words.append((word, f))
        return
    for p,q in ((2,5),(5,2)):
        visit(insert(insert(f,n,p),n+p,q), n+7, word+(p,q))

visit([1], 0, ())
assert len(words) == 1024
print("Enumerated 1024 full polynomials;", round(monotonic()-start,2), "seconds", flush=True)

def positive_sturm(a, bits):
    # Enclose the coefficients of each monic Sturm polynomial in units 2^-bits.
    # This fast path succeeds only when every negative remainder has positive
    # leading coefficient and degree exactly one less than the divisor.
    d = len(a)-1
    if min(a) <= 0:
        return False
    if d <= 1:
        return True
    D = 1 << bits
    mask = D-1
    lc = a[-1]
    al = [(v << bits)//lc for v in a[:-1]]
    ah = [((v << bits)+lc-1)//lc for v in a[:-1]]
    bl = [(j*v)//d for j,v in enumerate(al[1:],1)]
    bh = [(j*v+d-1)//d for j,v in enumerate(ah[1:],1)]
    while bl:
        # For monic A,B the negative remainder is (t+q)B-A.
        # The leading 1 of each monic polynomial is implicit.
        ql, qh = al[-1]-bh[-1], ah[-1]-bl[-1]
        if ql < 0:
            return False
        lo = [((ql*b) >> bits) + prev - x
              for b,prev,x in zip(bl,[0]+bl,ah)]
        if min(lo) <= 0:
            return False
        if len(lo) == 1:
            return True
        hi = [((qh*b+mask) >> bits) + prev - x
              for b,prev,x in zip(bh,[0]+bh,al)]
        L,H = lo[-1],hi[-1]
        al,ah = bl,bh
        bl = [(v << bits)//H for v in lo[:-1]]
        bh = [((v << bits)+L-1)//L for v in hi[:-1]]
    return True

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def primitive(a):
    trim(a)
    if a:
        g = gcd(*a)
        if g > 1:
            return [x//g for x in a]
    return a

def exact_chain(a):
    seq = [primitive(a[:])]
    b = primitive([j*a[j] for j in range(1,len(a))])
    while b:
        r = seq[-1][:]
        seq.append(b)
        while len(r) >= len(b):
            shift = len(r)-len(b)
            scale = abs(b[-1])
            top = r[-1] if b[-1] > 0 else -r[-1]
            r = [x*scale for x in r]
            for j,v in enumerate(b):
                r[j+shift] -= top*v
            trim(r)
        b = primitive([-x for x in r])
    return seq

def exact_quotient(a,b):
    a = a[:]
    q = [0]*(len(a)-len(b)+1)
    for k in reversed(range(len(q))):
        q[k],rem = divmod(a[k+len(b)-1],b[-1])
        assert not rem
        for j,v in enumerate(b):
            a[k+j] -= q[k]*v
    assert not any(a)
    return q

def variations(s):
    s = [x > 0 for x in s if x]
    return sum(a != b for a,b in zip(s,s[1:]))

precision = {}
fallbacks = Counter()
def certify(a):
    d = len(a)-1
    bits = precision.get(d,384)
    while bits <= 1536:
        if positive_sturm(a,bits):
            precision[d] = bits
            # Terminal constant proves gcd=1; positive leading and constant
            # coefficients give the actual Sturm variations at -inf, 0, +inf.
            return d,d,d,0,0
        bits *= 2
    fallbacks[d] += 1
    seq = exact_chain(a)
    if len(seq[-1]) > 1:
        seq = exact_chain(exact_quotient(a,seq[-1]))
    assert len(seq[-1]) == 1
    return (d, len(seq[0])-1,
            variations([p[-1]*(-1)**(len(p)-1) for p in seq]),
            variations([p[0] for p in seq]),
            variations([p[-1] for p in seq]))

def independent_slice(word,i):
    # Direct truncated formal substitution: F_k = 1+w_k F_s F_t,
    # where w_x=u*y*z/x and cyclically. A term w^h from F^a contributes
    # to exponent vector a+|h|*(1,1,1)-2h. No determinant is used here.
    zero = (0,0,0)
    one = {zero:1}
    def mul(A,B,r):
        C = {}
        for h,v in A.items():
            room = r-sum(h)
            for k,w in B.items():
                if sum(k) <= room:
                    m = tuple(x+y for x,y in zip(h,k))
                    C[m] = C.get(m,0)+v*w
        return C
    f = {(1,0,0):1}
    for r in word:
        F = [one]*3
        for _ in range(r):
            new = []
            for s in range(3):
                g = dict(one)
                for k,v in mul(F[(s+1)%3],F[(s+2)%3],r-1).items():
                    h = list(k)
                    h[s] += 1
                    g[tuple(h)] = v
                new.append(g)
            F = new
        powers = []
        for s in range(3):
            p = [one]
            for _ in range(max(a[s] for a in f)):
                p.append(mul(p[-1],F[s],r))
            powers.append(p)
        out = {}
        for a,v in f.items():
            series = mul(mul(powers[0][a[0]],powers[1][a[1]],r),
                         powers[2][a[2]],r)
            for h,w in series.items():
                if sum(h) == r:
                    b = tuple(x+r-2*k for x,k in zip(a,h))
                    out[b] = out.get(b,0)+v*w
        f = out
    return [f.get((2*i+1,2*j,70-2*i-2*j),0) for j in range(36-i)]

digest = sha256()
nonzero = zero_slices = roots = 0
for i in [1,2,0,*range(3,36)]:
    offset = 36*i-i*(i-1)//2
    hist = Counter()
    for word,f in words:
        a = f[offset:offset+36-i]
        assert a == a[::-1]
        digest.update((",".join(map(str,a))+"\n").encode("ascii"))
        if not any(a):
            hist["zero"] += 1
            zero_slices += 1
            continue
        result = certify(trim(a[:]))
        hist[result] += 1
        d,p,vm,v0,vp = result
        nonzero += 1
        roots += vm-vp
        if vm-vp != p:
            direct = independent_slice(word,i)
            assert direct == a
            print("COUNTEREXAMPLE:", word, "i =",i, "ascending coefficients =",direct,
                  "(deg S, deg P, V(-inf), V(0), V(+inf)) =",result, flush=True)
            raise SystemExit
    print("i =",i, dict(hist), "elapsed =",round(monotonic()-start,2), flush=True)

print("nonzero =", nonzero, "zero =",zero_slices, "distinct real roots counted by slice =",roots)
print("coefficient SHA256 =",digest.hexdigest(), "exact PRS fallbacks =",dict(fallbacks))
```
