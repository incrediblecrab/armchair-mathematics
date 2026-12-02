```python
from functools import cache
from math import comb, prod
from collections import Counter

# Start with every rational point of PG(n-1,q). In a decomposition
# V=C+A+B+T (direct sum), add m generic points on C+A and l on C+B,
# all coordinates algebraically independent over F_q within their supports.
# Both A and B have positive dimension: the two supports are incomparable.
# Finally truncate to rank r. Test all q,m,l by polynomial arithmetic.

def template(c, a0, b0, t0, r):
    n = c+a0+b0+t0
    d, e = c+a0, c+b0
    ambient = (c,a0,b0,0,t0)
    states = []
    # Type of a rational subspace W: core intersection k, pure projection
    # dimensions a,b in (C+A+B)/C, mixed graph dimension z, outside rank t.
    for k in range(c+1):
        for a in range(a0+1):
            for b in range(b0+1):
                for z in range(min(a0-a,b0-b)+1):
                    for t in range(t0+1):
                        w = (k,a,b,z,t)
                        ga,gb,gs = d-k-a,e-k-b,c+a0+b0-k-a-b-z
                        for i in range(ga) if ga else (-1,):
                            for j in range(gb) if gb else (-1,):
                                s = max(i,0)+max(j,0)
                                if gs and s >= gs:
                                    continue
                                rank = sum(w)+s
                                if rank < r:
                                    states.append((rank,w,i,j))
    states.sort()
    states.append((r,ambient,-1,-1))
    return states

def engine(states,q):
    ranks = [s[0] for s in states]
    r = ranks[-1]
    @cache
    def ga(n,k):
        if not 0 <= k <= n:
            return 0
        if k == 0 or k == n:
            return 1
        return ga(n-1,k-1)+q**k*ga(n-1,k)
    @cache
    def gl(z):
        return prod(q**z-q**i for i in range(z))
    @cache
    def sub(w,v):
        k,a,b,z,t = w
        K,A,B,Z,T = v
        if k>K or a>A or b>B or t>T or a+b+z>A+B+Z:
            return 0
        mid = 0
        for h in range(max(0,z-Z),min(z,A-a,B-b)+1):
            # h mixed dimensions within A+B of the upper subspace;
            # z-h dimensions project onto its upper mixed part.
            mid += (ga(A-a,h)*ga(B-b,h)*gl(h)*ga(Z,z-h)
                    *q**((A+B-a-b-h)*(z-h)))
        if not mid:
            return 0
        return (ga(K,k)*ga(A,a)*ga(B,b)*mid*ga(T,t)
                *q**((K-k)*(a+b+z)+(K+A+B+Z-k-a-b-z)*t))
    rows = []
    for h,(R,v,I,J) in enumerate(states):
        row = []
        for f,(s,w,i,j) in enumerate(states[:h]):
            if s >= R or (I >= 0 and not 0 <= i <= I) or (J >= 0 and not 0 <= j <= J):
                continue
            mult = sub(w,v)
            if mult:
                row.append((f,mult*(comb(I,i) if I>=0 else 1)*(comb(J,j) if J>=0 else 1),
                            max(i,0) if I<0 else 0,max(j,0) if J<0 else 0))
        rows.append(row)
    pairs = [(a,b) for a in range(1,r-1) for b in range(a+2,r-1)]
    def run(m,l,check=False):
        ca = [comb(m,i) for i in range(r)]
        cb = [comb(l,j) for j in range(r)]
        down = [[(i,z*ca[a]*cb[b]) for i,z,a,b in row if ca[a] and cb[b]] for row in rows]
        lo = [1]
        for row in down[1:]:
            lo.append(-sum(z*lo[i] for i,z in row))
        hi = [0]*len(rows)
        hi[-1] = 1
        for j in reversed(range(len(rows))):
            for i,z in down[j]:
                hi[i] -= z*hi[j]
        assert hi[0] == lo[-1]
        N = (-1)**r*hi[0]
        A = {a:(-1)**r*sum(lo[j]*hi[j] for j,t in enumerate(ranks) if a==t)
             for a in range(1,r-1)}
        B = {}
        for a in sorted(set(a for a,b in pairs)):
            v = [0]*len(rows)
            for j,t in enumerate(ranks):
                if t == a:
                    v[j] = lo[j]
                elif a < t < r-1:
                    v[j] = -sum(z*v[i] for i,z in down[j])
            for i,b in pairs:
                if i == a:
                    B[a,b] = (-1)**r*sum(v[j]*hi[j] for j,t in enumerate(ranks) if t==b)
        sl = tuple(A[a]*A[b]-N*B[a,b] for a,b in pairs)
        if not check:
            return sl
        g = (N,sum(A.values())-(r-2)*N,sum(B[a,b]-A[a]-A[b]+N for a,b in pairs))
        D = g[1]**2-4*g[0]*g[2]
        # Independent bottom row of Q^{-1}, followed by multiplication by Z.
        f = [[1]+[0]*r]
        for j,row in enumerate(down[1:],1):
            h = [0]*(r+1)
            for i,z in row:
                u = ranks[j]-ranks[i]
                z *= -(-1)**u
                for a in range(ranks[i]+1):
                    val = z*f[i][a]
                    for b in range(u+1):
                        h[a+b] += val
            f.append(h)
        h = f[-1][:]
        for i,z in down[-1]:
            u = r-ranks[i]
            for a in range(ranks[i]+1):
                h[a+u] += (-1)**u*z*f[i][a]
        assert h == [sum(y*comb(r-1-2*k,j-k) for k,y in enumerate(g)
                         if 0 <= j-k <= r-1-2*k) for j in range(r+1)]
        return N,A,B,sl,g,D,h[:-1]
    return run

def differences(seq):
    out = []
    while seq:
        out.append(seq[0])
        seq = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(seq,seq[1:])]
    return out

def certify(c,a,b,t,r):
    n,d,e = c+a+b+t,c+a,c+b
    states = template(c,a,b,t,r)
    # A flag chooses at most d-1 and e-1 individual generic points from
    # the respective groups before the whole support is forced. Products
    # of two flag sums thus have degrees at most 2d-2,2e-2 in m,l.
    # After q=2+u each unsigned containment polynomial has nonnegative
    # coefficients. At q=3 the sum of absolute chain terms of any single
    # Mobius flag sum is bounded by the number of all subchains.
    points = (3**n-1)//2+2*(d+e-2)
    bound = 2**(1+2*(d+e-2))*(2**(r-1)*points**r)**2
    base = 1 << (bound.bit_length()+2)
    ev = engine(states,base+2)
    grid = [differences([ev(i,j) for j in range(2*e-1)]) for i in range(2*d-1)]
    table = [differences(list(col)) for col in zip(*grid)]
    cert,mins,terms,bad = {},{},0,[]
    for j,col in enumerate(table):
        for i,V in enumerate(col):
            for p,x in enumerate(V):
                co = []
                for k in range(n*(n-1)+1):
                    v = x % base
                    if 2*v >= base:
                        v -= base
                    assert abs(v) <= bound
                    co.append(v)
                    x = (x-v)//base
                assert not x
                cert[i,j,p] = co
                if i == j == 0:
                    assert co[0] > 0
                for k,v in enumerate(co):
                    if v:
                        terms += 1
                        mins[p] = min(mins.get(p,v),v)
                    if v < 0:
                        bad.append((p,i,j,k,v))
    def eval_cert(p,q,m,l):
        return sum(comb(m,i)*comb(l,j)*sum(v*(q-2)**k for k,v in enumerate(co) if v)
                   for (i,j,h),co in cert.items() if h == p and i <= m and j <= l)
    q,m,l = 3,2*d+1,2*e+3
    chk = engine(states,q)(m,l,True)
    assert chk[3] == tuple(eval_cert(p,q,m,l) for p in range(len(chk[3])))
    if bad:
        for q in (2,3,7,31,257):
            for m,l in ((1,1),(3,7),(30,1),(1,30),(q,q*q),(q*q,q),(q**4,q**2),(q**2,q**4)):
                if any(eval_cert(p,q,m,l) < 0 for p in mins):
                    hit = engine(states,q)(m,l,True)
                    print("NEGATIVE PAIR SLACK: (c,a,b,t,r,q,m,l); N,A,B,sl,g,D,H*",
                          (c,a,b,t,r,q,m,l),hit,flush=True)
                    if hit[5] < 0:
                        raise SystemExit
                    return terms,mins,bad[:1],chk
    return terms,mins,bad[:1],chk

for n,r in ((5,5),(6,5),(6,6),(7,5),(7,6)):
    count,terms,failed,mins = 0,0,[],{}
    for c in range(n-1):
        for a in range(1,n-c):
            for b in range(a,n-c-a+1):
                t = n-c-a-b
                z,mm,bad,chk = certify(c,a,b,t,r)
                count += 1
                terms += z
                for p,v in mm.items():
                    mins[p] = min(mins.get(p,v),v)
                if bad:
                    failed.append(((c,a,b,t),bad))
                if n == r == 6 and (c,a,b,t) == (1,2,2,1):
                    print("checkpoint c,a,b,t,r,q,m,l = 1,2,2,1,6,3,7,9; N,A,B,sl,g,D,H*",
                          chk,flush=True)
    print("n,r,templates,nonzero coefficients,minimum nonzero by pair,failed templates and first",
          n,r,count,terms,mins,len(failed),failed[:2],flush=True)
```
