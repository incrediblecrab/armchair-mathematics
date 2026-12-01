```python
from math import comb, gcd

def window(a, b, k, c):
    s = 0
    for j in range(len(b) + k):
        if j < len(b):
            s += b[j]
        if j > k:
            s -= b[j-k-1]
        a[j] += c*s

def endpoints(R):
    Q, P = {}, [{}, {}]
    for n in range(2, R+1):
        q = [(-1)**n]*(n-1)
        for k in range(1, n-1):
            window(q, Q[n-k], k, (-1)**(k+1)*comb(n,k))
        Q[n] = q
        for e in (0, 1):
            p = [(-1)**(n+1)]*n
            for k in range(1, n-1):
                window(p, P[e][n-k], k, (-1)**(k+1)*comb(n,k)*2**k)
            for k in range(n-1):
                window(p, Q[n-k], k+1, (-1)**k*comb(n,k))
            window(p, [1], n-1, (-1)**n * 2**(n-1) * (n if e else 1))
            P[e][n] = p
    return P

def literal(h):
    r = 7
    cols = [1<<i for i in range(r)] + [127^(1<<i) for i in range(r)] + [127]
    N = 1<<len(cols)
    basis, rk = [()]*N, [0]*N
    for m in range(1,N):
        b = m & -m
        B = basis[m^b]
        a = cols[b.bit_length()-1]
        for u in B:
            a = min(a, a^u)
        basis[m] = tuple(sorted((*B, a), reverse=True)) if a else B
        rk[m] = len(basis[m])
    C = 63 | (1<<13)
    assert rk[C] == 6
    rk[C] += h
    bits = [1<<i for i in range(len(cols))]
    flats = {m for m in range(N) if all(m&b or rk[m|b]>rk[m] for b in bits)}
    H, mu = {0:[1]}, {0:{0:1}}
    for t in sorted(flats-{0}, key=rk.__getitem__):
        coeff = {}
        w = (t-1)&t
        while True:
            if w in flats:
                for f,z in mu[w].items():
                    if f not in coeff:
                        coeff[f] = [0]*(rk[t]-rk[f]+1)
                    coeff[f][rk[w]-rk[f]] += z
            if not w:
                break
            w = (w-1)&t
        mu[t] = {t:1}
        ht = [0]*rk[t]
        for f,a in coeff.items():
            mu[t][f] = a[-1] = -sum(a)
            k, prefix = rk[t]-rk[f], 0
            for j in range(k):
                prefix += a[j]
                q = (-1)**(k+1)*prefix
                for i,z in enumerate(H[f]):
                    ht[i+j] += z*q
        H[t] = ht
    return [sum(rk[m]==j for m in flats) for j in range(r+1)], H[N-1]

def gamma(a):
    d = len(a)-1
    rem, g = a[:], []
    for j in range(d//2+1):
        c = rem[j]
        g.append(c)
        for k in range(d-2*j+1):
            rem[j+k] -= c*comb(d-2*j,k)
    assert not any(rem)
    return g

def dyadsign(g, p, q):
    # Sign at -p/2^q, using homogeneous integer Horner evaluation.
    w, shift = g[-1], 0
    for a in reversed(g[:-1]):
        shift += q
        w = -p*w + (a<<shift)
    return (w>0)-(w<0)

def separators(a,b,r):
    m = len(a)-1
    assert min(a[0], b[0], a[-1], b[-1]) > 0
    for depth in (0,2,4,6,8):
        pts = []
        wanted = -1
        for e in range(-r-3, r+4):
            q = max(0,depth-e)
            for j in range(1<<depth,2<<depth):
                p = j<<max(0,e-depth)
                if dyadsign(a,p,q) == wanted and dyadsign(b,p,q) == wanted:
                    v = gcd(p,1<<q)
                    pts.append((-p//v,(1<<q)//v))
                    wanted = -wanted
                    if len(pts) == m-1:
                        return depth,pts
    return None

R = 80
P0,P1 = endpoints(R)
for h in (0,1):
    counts,H = literal(h)
    print("literal",7,h,counts,H,flush=True)
    assert all(64*(z-a)==h*(b-a) for z,a,b in zip(H,P0[7],P1[7]))

A = [1]
depths = {}
for r in range(2,R+1):
    A = [(k+1)*(A[k] if k<len(A) else 0)+(r-k)*(A[k-1] if k else 0)
         for k in range(r)]
    assert [b-a for a,b in zip(P0[r],P1[r])] == [z<<(r-1) for z in A]
    if r<7:
        continue
    a,b = gamma(P0[r]),gamma(P1[r])
    ans = separators(a,b,r)
    if ans is None:
        print("unresolved rank",r,"gamma endpoints",a,b,flush=True)
        break
    depth,pts = ans
    depths[depth] = depths.get(depth,0)+1
    if r in (7,8):
        print("rank",r,"base gamma",a,"increment gamma",gamma(A),"separators",pts,flush=True)
    if r in (20,40,60,80):
        print("certified through",r,"mesh-depth histogram",depths,flush=True)
else:
    print("ALL PASS",7,R,"number of (r,h) pairs",sum((1<<(r-1))+1 for r in range(7,R+1)),flush=True)
```
