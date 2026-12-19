```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import factorial, prod
from time import monotonic
import numpy as np

n = 14
primes = (998244353, 469762049, 1004535809, 167772161)
bound = factorial(n) * (2*n)**n
assert prod(primes) > 2*bound

def partitions(s, cap):
    if s == 0:
        yield ()
    for a in range(min(s, cap), 0, -1):
        for tail in partitions(s-a, a):
            yield (a,) + tail

parts = sorted(partitions(n, n))
N = len(parts)
prefix = [tuple(accumulate(a + (0,)*(n-len(a)))) for a in parts]
dom = [[j for j in range(i+1) if all(x <= y for x,y in zip(prefix[j], prefix[i]))]
       for i in range(N)]
z = [prod(r**m * factorial(m) for r,m in Counter(a).items()) for a in parts]

@cache
def character(beta, rho):
    if not rho:
        return 1
    r, rest = rho[0], rho[1:]
    total = 0
    for i,b in enumerate(beta):
        v = b-r
        if v < 0 or v in beta:
            continue
        crossings = sum(v < x < b for x in beta)
        new = tuple(sorted(beta[:i] + beta[i+1:] + (v,), reverse=True))
        total += (-1)**crossings * character(new, rest)
    return total

betas = [tuple((a[i] if i < len(a) else 0)+n-1-i for i in range(n)) for a in parts]
X = np.array([[character(b,r) for r in parts] for b in betas], dtype=np.int64)
XT = np.ascontiguousarray(X.T)
assert np.array_equal(XT @ X, np.diag(z))
character.cache_clear()
offset = [i*(i+1)//2 for i in range(N+1)]
start = monotonic()
print("shapes", N, "dominated pairs", sum(map(len,dom)), flush=True)

def interpolate(p, k, exps, L):
    m = 1 << max(L).bit_length()
    w = pow(3, (p-1)//m, p)
    assert pow(w,m//2,p) == p-1
    grid = np.array([3*pow(w,j,p)%p for j in range(m)], dtype=np.int64)
    qp = np.ones((m,1+max(n,max(map(max,exps)))), dtype=np.int64)
    for r in range(1,qp.shape[1]):
        qp[:,r] = qp[:,r-1]*grid % p
    weights = np.empty((m,N), dtype=np.int64)
    cells = np.empty_like(weights)
    for i,rho in enumerate(parts):
        weights[:,i] = pow(z[i],-1,p)
        for r in rho:
            u = qp[:,r]
            f = 1+u if k == 2 else 1+u+(u*u % p)
            weights[:,i] = weights[:,i]*(f % p) % p
        cells[:,i] = 1
        for e in exps[i]:
            cells[:,i] = cells[:,i]*(1-qp[:,e]) % p

    Y = np.empty((m,offset[-1]), dtype=np.int64)
    assert p*int(np.abs(X).sum(axis=1).max()) < 2**63
    assert 8*(p-1)**2+p < 2**63
    for lo in range(0,m,8):
        s = slice(lo,lo+8)
        H = (((weights[s,None,:]*X[None,:,:]) % p) @ XT) % p
        for i in reversed(range(N)):
            v = H[:,i,:i+1] % p
            inv = np.array([pow(int(a),-1,p) for a in v[:,i]], dtype=np.int64)
            row = v*inv[:,None] % p
            Y[s,offset[i]:offset[i+1]] = row*cells[s,i,None] % p
            if i:
                H[:,:i,:i] -= v[:,:i,None]*row[:,None,:i]
                if (N-i) % 8 == 0:
                    H[:,:i,:i] %= p

    rev = [int(f"{j:0{m.bit_length()-1}b}"[::-1],2) for j in range(m)]
    Y[:] = Y[rev]
    h = 1
    while h < m:
        W = Y.reshape(-1,2*h,offset[-1])
        left, right = W[:,:h,:], W[:,h:,:]
        tw = np.array([pow(w,-j*(m//(2*h)),p) for j in range(h)], dtype=np.int64)
        u = right*tw[None,:,None] % p
        right[:] = (left-u) % p
        left[:] = (left+u) % p
        h *= 2
    scale = np.array([pow(m,-1,p)*pow(3,-d,p)%p for d in range(m)], dtype=np.int64)
    Y *= scale[:,None]
    Y %= p
    rows = []
    for i in range(N):
        a = Y[:,offset[i]:offset[i+1]]
        assert not a[L[i]+1:].any(), ("degree",p,k,parts[i],L[i])
        assert not a[:,sorted(set(range(i+1))-set(dom[i]))].any(), ("dominance",parts[i])
        rows.append(np.ascontiguousarray(a[:L[i]+1,dom[i]].T,dtype=np.uint32))
    return rows

mods = list(accumulate(primes,lambda a,b:a*b))
inverses = [pow(mods[j-1],-1,primes[j]) for j in range(1,len(primes))]
M = mods[-1]

for k in (2,3):
    # With zero-based column j, the arm is r-1-j, not r-j.
    exps = [[r-1-j+k*(1+sum(s>j for s in mu[i+1:]))
             for i,r in enumerate(mu) for j in range(r)] for mu in parts]
    L = list(map(sum,exps))
    for mu,ell in zip(parts,L):
        assert ell == sum(r*(r-1)//2 for r in mu)+k*(n+sum(i*r for i,r in enumerate(mu)))
    residues = []
    for p in primes:
        residues.append(interpolate(p,k,exps,L))
        print("interpolated",k,p,"seconds",round(monotonic()-start,1),flush=True)

    stats = Counter()
    largest = (0,None)
    first_negative = None
    for i,mu in enumerate(parts):
        for idx,j in enumerate(dom[i]):
            rr = [a[i][idx].tolist() for a in residues]
            b = []
            for t in zip(*rr):
                x = t[0]
                for h in range(1,len(primes)):
                    x += mods[h-1]*(((t[h]-x)*inverses[h-1]) % primes[h])
                if x > M//2:
                    x -= M
                assert abs(x) <= bound
                b.append(x)
            if j == i:
                diag = [1]
                for e in exps[i]:
                    diag = [x-y for x,y in zip(diag+[0]*e,[0]*e+diag)]
                assert b == diag
            for _ in range(n):
                b = list(accumulate(b))
                assert b.pop() == 0, ("division",mu,parts[j],k)
            assert len(b) == L[i]-n+1 and b == b[::-1]
            stats["pairs"] += 1
            stats["positive coefficients"] += sum(x>0 for x in b)
            stats["zero coefficients in 0..L-n"] += b.count(0)
            stats["negative coefficients"] += sum(x<0 for x in b)
            if not any(b):
                stats["zero polynomials"] += 1
                continue
            stats["nonzero polynomials"] += 1
            nz = [d for d,x in enumerate(b) if x]
            stats["polynomials with internal zeros"] += len(nz) != nz[-1]-nz[0]+1
            peak = max(b)
            if peak > largest[0]:
                largest = (peak,(mu,parts[j],b.index(peak)))
            if min(b)<0 and first_negative is None:
                d = next(d for d,x in enumerate(b) if x<0)
                first_negative = (mu,parts[j],k,d,b[d])
    print("RESULT",k,"max L",max(L),dict(stats),"largest",largest,
          "first negative",first_negative,flush=True)
    del residues
```
