```python
from pathlib import Path
from subprocess import run
from math import factorial, comb
from time import monotonic
from hashlib import sha256
from sympy import isprime

w = Path("/tmp/lis-toda-a7vead2g")
W = int((w/"width").read_text())
pr = [tuple(map(int, s.split())) for s in (w/"primes").read_text().splitlines()]
ns = (10, 1281, 1282, 1568)
K = 166
assert len({p for p, r in pr}) == len(pr)
assert all(isprime(p) and p < 2**48 and pow(r, 2048, p) == p-1 for p, r in pr)
start = monotonic()
X = [0]*(4*K)
M = 1
for i in range(0, len(pr), W):
    block = pr[i:i+W]
    data = "".join(f"{p} {r}\n" for p,r in block).encode()
    out = run([str(w/"t")], input=data, capture_output=True, check=True).stdout
    if i == 0:
        assert out == (w/"batch0").read_bytes()
    lines = out.splitlines()
    assert len(lines) == len(block) == W
    for line, (p,r) in zip(lines, block):
        m, *row = map(int, line.split())
        assert m == p and len(row) == len(X) and all(0 <= v < p for v in row)
        assert row[:K] == [1,16795,569794,1604098,1100902,296326,38281,2521,81,1]+[0]*(K-10)
        for t,n in enumerate(ns):
            assert row[t*K:t*K+2] == [1,(comb(2*n,n)//(n+1)-1)%p]
        inv = pow(M,-1,p)
        X = [x + M*((inv*(v-x))%p) for x,v in zip(X,row)]
        M *= p
assert M > factorial(1568)
print("CRT", len(pr), "primes;", M.bit_length(), "bits;", round(monotonic()-start,2), "seconds", flush=True)

S, D = 2**256, 10**15
def up(a,b):
    return -(-a//b)

for t,n in enumerate(ns[1:],1):
    exact = [0]+X[t*K:(t+1)*K]
    nf = factorial(n)
    assert all(0 < v <= nf for v in exact[1:]) and sum(exact) < nf
    digest = sha256(("\n".join(format(x,"x") for x in exact[1:])+"\n").encode()).hexdigest()
    B = [nf]
    for s in range(n):
        B.append(B[-1]*(n-s)//(s+1)**2)
    # If row 2 has length >= k+1, the top two rows have total size h >= 2k+2.
    # Dropping column constraints between them and the tail costs at most
    # binom(n,h)^2 times the two-row dimension-square sum times (n-h)!.
    E = [0]*(n+2)
    for h in range(n,-1,-1):
        E[h] = E[h+1] + (B[h] << (2*h))
    lo = exact + [0]*(n+1-K)
    hi = lo.copy()
    overlap = range(164 if n==1568 else 151, K+1)
    for k in range(overlap.start,n+1):
        A = term = B[k]
        for s in range(k,n):
            h = s-k
            term = term*((2*s+1)*(2*s)*(n-s))//((h+1)*(2*s-h)*(s+1)**2)
            A += term if h%2 else -term
        err = E[min(n+1,2*k+2)]
        if k <= K:
            assert A-err <= exact[k] <= A
        else:
            assert 0 < A-err <= A
            lo[k],hi[k] = A-err,A
    assert len(lo)==n+2 and lo[0]==hi[0]==lo[-1]==hi[-1]==0
    assert sum(lo) <= nf <= sum(hi)
    print("n", n, "exact prefix SHA256", digest, "verified overlap", (overlap.start,K), flush=True)
    l,u = [0]*(n+2),[0]*(n+2)
    for k in range(1,n+1):
        l[k] = S*lo[k-1]*lo[k+1]//hi[k]**2
        u[k] = up(S*hi[k-1]*hi[k+1],lo[k]**2)
    for j in range(20):
        assert all(0 <= a <= b for a,b in zip(l,u))
        k = max(range(1,n+1),key=l.__getitem__)
        m = max(u)
        assert m < S, ("positivity unresolved",n,j,u.index(m))
        contenders = [i for i in range(1,n+1) if u[i] >= l[k]]
        above = (sum(8*a>3*S for a in l),sum(8*b>3*S for b in u))
        print("j",j,"maximizers",contenders,"10^15*max in",
              (D*l[k]//S,up(D*m,S)),"sites above 3/8",above,flush=True)
        if 8*m <= 3*S:
            break
        nl,nu = [0]*(n+2),[0]*(n+2)
        for k in range(2,n):
            nl[k] = l[k]**2*(S-u[k-1])*(S-u[k+1])//(S*(S-l[k])**2)
            nu[k] = up(u[k]**2*(S-l[k-1])*(S-l[k+1]),S*(S-u[k])**2)
        l,u = nl,nu
    else:
        print("barrier unresolved",n,flush=True)
```
