```python
from collections import Counter
from functools import cache
from itertools import product
from math import factorial, prod

def cells(lam):
    for i, row in enumerate(lam):
        for j in range(1, row + 1):
            yield i, j

def armleg(lam, i, j):
    return lam[i] - j, sum(row >= j for row in lam[i+1:])

def balanced(x, count, w):
    bits = w * count
    raw = (x % (1 << bits)).to_bytes(bits // 8, "little")
    step, base, carry = w // 8, 1 << w, 0
    out = []
    for pos in range(0, len(raw), step):
        v = int.from_bytes(raw[pos:pos+step], "little") + carry
        carry = int(2*v >= base)
        out.append(v - carry*base)
    return out

def experiment(mu):
    n = sum(mu)
    D = sum(k*(k-1)//2 for k in mu)
    B = sum(i*k for i, k in enumerate(mu, 1))
    # Macdonald duality sends e_j to g_j and J_{mu'}(t,q) to J_mu(q,t).
    # Thus the g-product coefficients have q-degree <= D+n, t-degree <= B-n
    # by (2.5). The conjugate source has width 3, so its Schur-to-e
    # determinants have at most 3! terms and there are <= (n+1)^3 shapes.
    schur_bound = 2**n * factorial(n)**2
    bound = max(6*(n+1)**3, B+1) * schur_bound
    w = 8*((bound.bit_length()+2+7)//8)
    Q = 1 << w
    stride, T = D+n+1, B-n
    slots = stride*(T+1)
    bits = w*slots
    mask = (1 << bits)-1

    # Generic coefficient packing: q=2^w, t=q^stride, modulo 2^bits.
    # All Pieri binomial denominators have odd images, hence are units.
    def factors(x, powers):
        for k, e in powers:
            assert k > 0
            s = w*k
            if s >= bits:
                continue
            if e > 0:
                for _ in range(e):
                    x = (x - (x << s)) & mask
            else:
                for _ in range(-e):
                    u = s
                    while u < bits:
                        x = (x + (x << u)) & mask
                        u *= 2
        return x

    @cache
    def successors(lam):
        nu = lam[:-1] + (0,)
        h = lam[-1]
        caps = [h] + [min(h, nu[i-1]-nu[i]) for i in range(1,len(nu))]
        out = []
        for ds in product(*(range(v+1) for v in caps)):
            if sum(ds) != h:
                continue
            eta = tuple(k+d for k,d in zip(nu,ds) if k+d)
            if eta == lam:
                continue
            assert eta > lam
            C = {j for k,d in zip(nu,ds) for j in range(k+1,k+d+1)}
            p = Counter()
            # Q_nu g_h = sum_eta psi_{eta/nu} Q_eta.
            # psi = product over R\C of b_nu(s)/b_eta(s).
            for i,d in enumerate(ds):
                if not d:
                    continue
                for j in range(1,nu[i]+1):
                    if j in C:
                        continue
                    a,l = armleg(nu,i,j)
                    A,L = armleg(eta,i,j)
                    p[a+stride*(l+1)] += 1
                    p[a+1+stride*l] -= 1
                    p[A+1+stride*L] += 1
                    p[A+stride*(L+1)] -= 1
            out.append((eta, tuple((k,e) for k,e in p.items() if e)))
        return out

    # J_mu=c'_mu Q_mu. Peel off the last part by inverse Pieri;
    # the coefficient of appending the last row unchanged is exactly one.
    cp = Counter()
    for i,j in cells(mu):
        a,l = armleg(mu,i,j)
        cp[a+1+stride*l] += 1
    todo = {(mu, ()): factors(1, cp.items())}
    packed = Counter()
    while todo:
        key = min(todo, key=lambda x: (-sum(x[0]), x[0], x[1]))
        lam, suffix = key
        v = todo.pop(key)
        if not v:
            continue
        tail = tuple(sorted(suffix+(lam[-1],), reverse=True))
        if len(lam) == 1:
            packed[tail] = (packed[tail]+v) & mask
            continue
        key = (lam[:-1], tail)
        todo[key] = (todo.get(key,0)+v) & mask
        for eta, p in successors(lam):
            key = (eta,suffix)
            todo[key] = (todo.get(key,0)-factors(v,p)) & mask

    generic = {}
    for rho, v in packed.items():
        co = balanced(v,slots,w)
        assert all(abs(c) <= bound for c in co)
        generic[rho] = [(k%stride,k//stride,c) for k,c in enumerate(co) if c]

    for m in (2,3):
        # q^(mj) g_j[1-z] has z^(j-k) coefficient (-1)^k e_k h_(j-k)
        # on the ordinary alphabet 1,q,...,q^(m-1).
        e, h = [1]+[0]*m, [1]+[0]*n
        for i in range(m):
            x = Q**i
            for j in range(m,0,-1):
                e[j] += x*e[j-1]
            for j in range(1,n+1):
                h[j] += x*h[j-1]
        g = [[(j-k,(-1)**k*e[k]*h[j-k]) for k in range(min(j,m)+1)]
             for j in range(n+1)]
        Z = [0]*(n+1)
        for rho, terms in generic.items():
            v = sum(c << (w*(i+m*(T-j))) for i,j,c in terms)
            poly = {0:v}
            for part in rho:
                nxt = Counter()
                for b,x in poly.items():
                    for u,y in g[part]:
                        nxt[b+u] += x*y
                poly = nxt
            for b,x in poly.items():
                Z[b] += x
        assert sum(Z) == 0
        pos = neg = zeros = pref = 0
        supports, witnesses = [], []
        for b in range(n):
            pref += Z[b]
            a = n-b
            value = (-1)**b * pref
            P = balanced(value,m*B+D+1,w)
            assert all(abs(c) <= (B+1)*schur_bound for c in P)
            assert sum(c << (w*i) for i,c in enumerate(P)) == value
            for _ in range(n):
                quotient = []
                v = 0
                for c in P[:-1]:
                    v -= c
                    quotient.append(v)
                assert P[-1] == v, ("inexact division",mu,m,a)
                P = quotient
            assert P == P[::-1]
            if a > min(mu[0],3*m):
                assert not any(P)
            if a == 1:
                assert sum(c << (w*i) for i,c in enumerate(P)) == prod(
                    (Q**(m*(i+1)+j-1)-1)//(Q-1) for i,j in cells(mu))
            nz = [d for d,c in enumerate(P) if c]
            if nz:
                lo,hi = nz[0],nz[-1]
                supports.append((a,lo,hi,len(nz),P[lo],P[hi]))
            pos += sum(c>0 for c in P)
            neg += sum(c<0 for c in P)
            zeros += P.count(0)
            witnesses.extend((mu,m,a,d,c) for d,c in enumerate(P) if c<0)
        print("mu,m,n,D,B:",mu,m,n,D,B,"positive/zero/negative:",pos,zeros,neg,
              "\n(a,first degree,last degree,nonzero count,endpoint coefficients):",
              supports,"\nfirst negative:",witnesses[:1],flush=True)

for r in (5,6,7):
    experiment((r+3,r,r-2))
```
