```python
from math import comb, isqrt, prod
from time import monotonic
import numpy as np

FIRST, STOP, P = 32768, 2**24, 2147483647
top = STOP + 16*(isqrt(STOP)+1) + 4096
sieve = np.ones(top+1, dtype=np.bool_)
sieve[:2] = False
for p in range(2, isqrt(top)+1):
    if sieve[p]:
        sieve[p*p::p] = False
pr = np.flatnonzero(sieve)
G = int(np.diff(pr).max())
print("maximum consecutive prime gap in sieve:", G, flush=True)

def check(m, choices):
    Dmax = max(b+r for b, l, r in choices)
    # W[s] = 2*D*(-1)^s*binom(2m,m-s)/binom(2m,m) modulo P,
    # where D = product(m+i, 1<=i<=Dmax). No modular division.
    suffix = [1]*(Dmax+1)
    for s in range(Dmax, 0, -1):
        suffix[s-1] = suffix[s]*(m+s) % P
    target = suffix[0]
    W, prefix = [], 2
    for s in range(Dmax+1):
        W.append(prefix*suffix[s] % P)
        prefix = -prefix*(m-s) % P
    Y = [x*s*s % P for s,x in enumerate(W)]
    nhit = 0
    for b,l,r in choices:
        earlier = {(W[a]-W[b]) % P for a in range(1,l+1)}
        for c in range(b+1, b+r):
            k = target-W[c]
            for d in range(c+1, b+r+1):
                key = (k+W[d]) % P
                if key not in earlier:
                    continue
                for a in range(1,l+1):
                    if (W[a]-W[b]) % P != key:
                        continue
                    nhit += 1
                    if (Y[a]-Y[b]+Y[c]-Y[d]) % P:
                        continue
                    ss = (a,b,c,d)
                    den = prod(range(m+1,m+d+1))
                    num = [(-1)**s * prod(range(m-s+1,m+1)) *
                           prod(range(m+s+1,m+d+1)) for s in ss]
                    z = [v if i%2 == 0 else -v for i,v in enumerate(num)]
                    if 2*sum(z) == den and sum(v*s*s for v,s in zip(z,ss)) == 0:
                        print("EXACT MATCH", (m,*ss), "vector=(binom(%d,%d)/2,0)"%(2*m,m),
                              flush=True)
                        cuts = sorted([m]+[m+t for s in ss for t in (-s,s)])
                        print("F(k) = parity of number of cuts < k; cuts", cuts)
                        for j in range(2*m+1,0,-1):
                            v = sum((-1)**(j-1-t+i)*comb(j-1,t)
                                    for i,t in enumerate(cuts) if t<j)
                            if v:
                                print("degree",j,"deficit",2*m+1-j)
                                break
                        raise SystemExit
    return nhit

t0 = monotonic()
totm = totb = totq = hits = skipped = 0
lo = FIRST
while lo < STOP:
    hi = 2*lo-1
    S = 8*(isqrt(hi)+1)
    H = S+2*G
    assert 2*H < lo and pr[-1] > hi+H
    assert S*S >= 48*(hi+S) and 12*S*S < 2**48
    # B_s=binom(2m,m-s)/C. B_S <= exp(-S^2/(m+S)) < 2^-48.
    # If b>=S the first moment equation gives B_a>1/4, while
    # a^2 B_a <= 3 S^2 B_S < 1/4, since s^2 B_s decreases past S.
    # The first two primes >m+S are <=m+H. If d reached both primes'
    # offsets, reduction modulo each would force c+d equal to that prime:
    # only c,d can survive and their squared offsets must agree. Thus d<=H.
    x0, x1 = lo-H, hi+H
    mark = np.zeros(x1-x0+1, dtype=np.bool_)
    for k in range(1, x1//(2*H+1)+1):
        i,j = np.searchsorted(pr, (max(2*H+1,(x0+k-1)//k), x1//k+1))
        mark[k*pr[i:j]-x0] = True
    # Marked integers have a prime factor p>2H. Clearing denominators
    # in the normalized equations excludes marks in [m-a+1,m] (all four
    # numerators vanish) and [m+b+1,m+d] (only c,d can survive, yet
    # c^2 != d^2 mod p). Hence a and d-b cannot exceed the respective runs.
    hband = 0
    for L in range(lo,hi+1,32768):
        R = min(hi,L+32767)
        mask = mark[L-H-x0:R+H-x0+1]
        N = len(mask)
        h = int(np.diff(np.r_[-1,np.flatnonzero(mask),N]).max()-1)
        hband = max(hband,h)
        # 1-B_s <= s^2/(m+1) by the product formula. Subtract b^2
        # times coordinate zero from coordinate two to obtain
        # (1/2-a^2/(m+1))*b^2 <= a^2+2*(d^2-b^2).
        # If m>=800h^2 this forces b<9h and d<=10h; all four signed
        # weights together then differ from an even integer by <1/2.
        if L >= 800*h*h:
            skipped += R-L+1
        else:
            idx = np.arange(N,dtype=np.int64)
            left = idx-np.maximum.accumulate(np.where(mask,idx,-1))
            right = np.minimum.accumulate(np.where(mask,idx,N)[::-1])[::-1]-idx
            M = np.arange(L+1,R+2,dtype=np.int64)
            l0 = left[H:H+len(M)]
            todo = {}
            for b in range(2,H-1):
                if (L+1-2*h*h)*b*b > 2*(L+1)*(3*h*h+4*b*h):
                    break
                l = np.minimum(l0,b-1)
                r = np.minimum(right[H+b+1:H+b+1+len(M)],H-b)
                ok = ((l >= 1) & (r >= 2) &
                      (2*(l*l + b*b + 2*(b+r)**2) >= M) &
                      ((M-2*l*l)*b*b <= 2*M*(l*l+2*r*(2*b+r))))
                for i in np.flatnonzero(ok):
                    amax,span = int(l[i]),int(r[i])
                    todo.setdefault(L+int(i),[]).append((b,amax,span))
                    totq += amax*comb(span,2)
                    totb += 1
            totm += len(todo)
            for m,choices in todo.items():
                hits += check(m,choices)
        if monotonic()-t0 > 225:
            print("stopped after inclusive m", R, "full modular search dimensions",
                  totm, "surviving (m,b)",totb, "quadruples",totq,
                  "first-coordinate modular hits",hits,"exact matches 0", flush=True)
            raise SystemExit
    print("completed through",hi,"max unmarked run",hband,
          "cumulative: block-excluded m",skipped,"modular search m",totm,
          "(m,b)",totb,"quadruples",totq,"modular hits on coordinate zero",hits,
          "exact matches 0",flush=True)
    lo *= 2
```
