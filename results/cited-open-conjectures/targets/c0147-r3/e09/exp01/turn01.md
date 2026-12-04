```python
from math import comb, gcd, isqrt, prod

def partitions(n, cap, length):
    if n == 0:
        yield ()
    elif length:
        for a in range(min(n, cap), (n + length - 1)//length - 1, -1):
            for tail in partitions(n-a, a, length-1):
                yield (a,) + tail

def digits(x, bits):
    base = 1 << bits
    mask = base - 1
    out = []
    while x:
        d = x & mask
        x >>= bits
        if d >= base//2:
            d -= base
            x += 1
        out.append(d)
    return out

def evaluate(coeff, bits):
    x = 0
    for d in reversed(coeff):
        x = (x << bits) + d
    return x

def widen(x, old, new):
    if not x or old == new:
        return x
    count = (x.bit_length() + 8*old - 1)//(8*old)
    a = x.to_bytes(old*count, "little")
    b = bytearray(new*count)
    for i in range(old):
        b[i::new] = a[i::old]
    return int.from_bytes(b, "little")

def experiment(m, k):
    n, ell = 2*m, 2*k-1
    # Cauchy at all ones bounds every Schur dimension of size <= n.
    dim = isqrt(comb(n + (2*k)**2 - 1, n))
    # l1 bound on N after clearing the common row denominator h_(2j)(A).
    U = dim * 4**k * comb(2*k+3, 4)
    small = (dim.bit_length()+7)//8
    wide = ((2*U).bit_length()+7)//8
    sw, ww, big = 8*small, 8*wide, 320
    Q, T = 1 << ww, 1 << big
    block = sw*((k-1)*n+1)
    blockmask = (1 << block)-1

    states = [p for d in range(n+1) for p in partitions(d, m+2, ell)]
    ids = {p:i for i,p in enumerate(states)}
    edges = [[[] for _ in range(ell+1)] for _ in range(ell)]
    for i,p in enumerate(states):
        for r,v in enumerate(p):
            if r+1 == len(p) or v > p[r+1]:
                parent = p[:r] + ((v-1,) if v>1 else ()) + p[r+1:]
                edges[r][len(p)].append((i, ids[parent]))

    # Horizontal-strip branching. Extend lower (shorter) rows first so
    # each must fit under the OLD row above it in partition order.
    # Slots represent z-degrees; within each slot are unsigned q-digits.
    F = [0]*len(states)
    F[ids[()]] = 1
    for l in range(1, 2*k+1):
        zletter = l > k
        shift = ((l-1) % k)*sw + (block if zletter else 0)
        source_mask = (1 << ((m+1)*block-shift))-1 if zletter else None
        height = min(l, ell)
        for r in reversed(range(height)):
            for length in range(r+1, height+1):
                if zletter:
                    for i,p in edges[r][length]:
                        F[i] += (F[p] & source_mask) << shift
                else:
                    for i,p in edges[r][length]:
                        F[i] += F[p] << shift

    D = {0:1}
    h = [1,0,0,0,0]
    for v in range(k):
        a = Q**v
        for s in range(1,5):
            h[s] += a*h[s-1]
        D = {t:(1+a*a)*D.get(t,0)-a*(D.get(t-1,0)+D.get(t+1,0))
             for t in range(-v-1,v+2)}
    us = range(m-2-k, m+1)
    weights = []
    for j in range(3):
        def weight(u):
            return sum(h[i]*h[2*j-i]*D.get(m-j+i-u,0)
                       for i in range(2*j+1))
        assert all(weight(u) == weight(n-u) for u in us)
        weights.append([weight(u)*(1 if u==m else 2) for u in us])

    def blocks(p):
        x = F[ids[p]]
        return [widen((x >> (u*block)) & blockmask, small, wide) for u in us]

    def numerator(vals, j):
        at_Q = sum(x*y for x,y in zip(vals, weights[j]))
        coeff = digits(at_Q, ww)
        assert sum(map(abs, coeff)) <= U
        return evaluate(coeff, big)

    norm = []
    for j in range(3):
        a,b = m+j,m-j
        exps = [a-c+k*(1+(c<=b)) for c in range(1,a+1)]
        exps += [b-c+k for c in range(1,b+1)]
        L = prod((T**e-1)//(T-1) for e in exps)
        Nmu = numerator(blocks((a,b)), j)
        assert Nmu
        g = gcd(L,Nmu)
        norm.append((L//g, Nmu//g, prod(exps), sum(exps)-n))

    # Per j: tested, zero polynomials, positive degrees, negative degrees,
    # zero degrees in [0,H], internal zero degrees.
    stats = [[0]*6 for _ in range(3)]
    latest = [None]*3
    first_negative = None
    for p in partitions(n, m+2, ell):
        if len(p) != ell:
            continue
        vals = blocks(p)
        for j in range(3):
            if p[0] > m+j:
                continue
            A,B,L1,H = norm[j]
            y,rem = divmod(A*numerator(vals,j), B)
            assert rem == 0, (m,k,j,p,"division")
            c = digits(y, big)
            # Exact polynomial-division certificate: the residual evaluates
            # to zero at T and every residual coefficient has magnitude < T.
            assert U*(L1+max(map(abs,c),default=0)) < T
            assert len(c) <= H+1
            c.extend([0]*(H+1-len(c)))
            assert c == c[::-1], (m,k,j,p,"reciprocity")
            pos = sum(x>0 for x in c)
            neg = sum(x<0 for x in c)
            st = stats[j]
            st[0] += 1
            st[1] += not (pos or neg)
            st[2] += pos
            st[3] += neg
            st[4] += H+1-pos-neg
            if pos or neg:
                lo = next(i for i,x in enumerate(c) if x)
                st[5] += H+1-2*lo-pos-neg
                if latest[j] is None or lo > latest[j][0]:
                    latest[j] = (lo,p,c[lo],H//2,c[H//2],H)
            if neg and first_negative is None:
                d = next(i for i,x in enumerate(c) if x<0)
                first_negative = ((m+j,m-j),p,k,d,c[d])
    print("m,k =",m,k,"stats by j =",stats,flush=True)
    print("latest onset by j (lo,lambda,leading,mid,c_mid,H) =",latest,flush=True)
    if first_negative:
        print("NEGATIVE TO VERIFY:",first_negative,flush=True)
    return [sum(col) for col in zip(*stats)]

total = [0]*6
for m in (9,12,15):
    for k in (3,4,5):
        total = [a+b for a,b in zip(total,experiment(m,k))]
print("TOTAL (tested,zero polynomials,positive degrees,negative degrees,zero degrees,internal zeros):",total)
```
