```python
from math import comb, factorial, isqrt

def occupancy(n, wanted):
    # F = n! Laguerre_n(2-x-1/x). For j >= 1, [x^j]F = S_j-S_{j+1}
    # by the given binomial sum. Laguerre's ODE gives the recurrence below.
    out = {}
    f1 = f2 = f3 = f4 = total = 0
    for j in range(n, min(wanted)-1, -1):
        if j == n:
            f = 1
        else:
            v = ((j+1)**2-2*n)*f1 + (2*n-(j+3)**2)*f3 + (n+j+4)*f4
            f, r = divmod(v, n-j)
            assert r == 0
        total += f
        if j in wanted:
            out[j] = total
        f1, f2, f3, f4 = f, f1, f2, f3
    return out

def direct_sum(n, k):
    term = comb(2*n-1, n-k)
    s = term
    for j in range(n, k, -1):
        term, r = divmod(term*j*j*(j-k)*(j+k-1),
                         (n-j+1)*(2*j-2)*(2*j-1))
        assert not r
        s = term - s
    return s

def error(n, k):
    m = 2*k+2
    if m > n:
        return 0
    return comb(n,m)**2 * factorial(n-m) * (comb(2*m,m)//(m+1))

# Enumerate RSK shapes by adding one box; dim is the number of tableaux.
dims = {(): 1}
checks = strict_excess = 0
for n in range(1, 25):
    new = {}
    for shape, dim in dims.items():
        for i in range(len(shape)+1):
            if i < len(shape) and i and shape[i] == shape[i-1]:
                continue
            child = (shape+(1,) if i == len(shape) else
                     shape[:i]+(shape[i]+1,)+shape[i+1:])
            new[child] = new.get(child, 0) + dim
    dims = new
    p, occ = [0]*(n+1), [0]*(n+1)
    for shape, dim in dims.items():
        p[shape[0]] += dim**2
        for i, length in enumerate(shape):
            if length-i > 0:
                occ[length-i] += dim**2
    assert sum(p) == factorial(n)
    ss = occupancy(n, set(range(1,n+1)))
    for k in range(1,n+1):
        assert ss[k] == direct_sum(n,k) == occ[k]
        assert max(0,ss[k]-error(n,k)) <= p[k] <= ss[k]
        checks += 1
        strict_excess += occ[k] > p[k]
print("RSK (n,k) checks, cases S>P:", checks, strict_excess, flush=True)

# [l*2^e,h*2^e] has integer endpoints. Outward coarsening avoids
# materializing billions of bits at depth 16; no floating point is used.
def pack(l,h,e=0):
    assert l <= h
    s = max(0,max(abs(l),abs(h)).bit_length()-512)
    return (l >> s, -((-h) >> s), e+s)

def step(a,b,c):
    al,ah,ae = a
    bl,bh,be = b
    cl,ch,ce = c
    prods = al*cl, al*ch, ah*cl, ah*ch
    sl = 0 if bl <= 0 <= bh else min(bl*bl,bh*bh)
    sh = max(bl*bl,bh*bh)
    e = min(2*be,ae+ce)
    return pack((sl << (2*be-e)) - (max(prods) << (ae+ce-e)),
                (sh << (2*be-e)) - (min(prods) << (ae+ce-e)), e)

def amplification(a,b,k):
    A,B,C = a[k-1],a[k],a[k+1]
    D,F,G = b[k-1],b[k],b[k+1]
    if min(v[0] for v in (A,B,C,D,F,G)) <= 0:
        return None
    e = D[2]+G[2]-2*F[2]+2*B[2]-A[2]-C[2]
    u,v = max(0,e),max(0,-e)
    return ((D[0]*G[0]*B[0]**2 << u, F[1]**2*A[1]*C[1] << v),
            (D[1]*G[1]*B[1]**2 << u, F[0]**2*A[0]*C[0] << v))

for n in (4096,16384):
    centers = [isqrt(16*n),isqrt(36*n),isqrt(isqrt(n**3))]
    # The value window c+-9 supplies q on c+-8 even at depth 16.
    # Pad the value window by 16 actual sites on each side.
    wanted = {k for c in centers for k in range(c-25,c+26)}
    ss = occupancy(n,wanted)
    assert all(ss[c] == direct_sum(n,c) for c in centers)
    for c in centers:
        a, precision = {}, []
        for k in range(c-25,c+26):
            s,err = ss[k],error(n,k)
            assert s > 0
            a[k] = pack(max(0,s-err),s)
            if err:
                precision.append((s//err).bit_length()-1)
        pos = neg = undecided = decr = incr = unknown = 0
        core_decr = 0
        hits = []
        depth_max = []
        best = (-1,None,None)
        for t in range(16):
            b = {k:step(a[k-1],a[k],a[k+1])
                 for k in range(min(a)+1,max(a))}
            for k,(lo,hi,_) in b.items():
                pos += lo > 0
                neg += hi < 0
                undecided += lo <= 0 <= hi
                if lo <= 0 and len(hits)<8:
                    hits.append(("entry",t+1,k,"negative" if hi<0 else "unresolved"))
            lower_max = upper_max = -1
            for k in range(min(b)+1,max(b)):
                r = amplification(a,b,k)
                if r is None:
                    unknown += 1
                    continue
                (ln,ld),(un,ud) = r
                if un < ud:
                    decr += 1
                    core_decr += abs(k-c)<=8
                elif ln > ld:
                    incr += 1
                    if len(hits)<8:
                        hits.append(("increase",t,k))
                else:
                    unknown += 1
                    if len(hits)<8:
                        hits.append(("unresolved amplification",t,k))
                fl,fu = 10**9*ln//ld,10**9*un//ud
                lower_max,upper_max = max(lower_max,fl),max(upper_max,fu)
                if fu > best[0]:
                    best = (fu,t,k)
            depth_max.append(lower_max if lower_max==upper_max
                             else (lower_max,upper_max))
            a = b
        print("n,c",n,c,"min floor(log2(S/E))",min(precision),
              "L entries (+,-,?)",(pos,neg,undecided),
              "amplifications (<,>,?)",(decr,incr,unknown),
              "fixed-core decreases",core_decr,flush=True)
        print("floor(1e9 * maximum amplification) by t:",depth_max,
              "largest upper floor (value,t,k):",best,"flags:",hits,flush=True)
```
