```python
from math import comb, factorial, isqrt
from collections import Counter
from sympy import integer_nthroot

# A failure at depth >12 in the window could depend on entries outside
# the original halo. Use complete rows to certify all subsequent depths.
N = 384
K = N // 2
M = N + K - 1
F = [factorial(i) for i in range(M+1)]
B = [[1]]
for m in range(1, 2*N+1):
    p = B[-1]
    B.append([1] + [a+b for a,b in zip(p,p[1:])] + [1])
sq = [[x*x for x in b] for b in B[:M+1]]
weights = [[(b[i]-b[i-1])**2 for i in range(1,m//2+1)]
           for m,b in enumerate(B[:M+1])]

U = [[1]+[0]*M, [1]*(M+1)]
for r in range(1,K):
    prev,cur = U[-2:]
    nxt = F[:r+2]
    for m in range(r+2,M-r+1):
        v = cur[m+1] + sum(w*cur[i]*cur[m+1-i]
                            for i,w in enumerate(weights[m],1))
        v -= sum(sq[m][i]*prev[i]*nxt[m-i] for i in range(1,m+1))
        assert cur[m] <= v <= F[m]
        nxt.append(v)
    U.append(nxt)
assert all(U[2][n] == B[2*n][n]//(n+1) for n in range(N+1))
print("Toda counts complete through k =", K, flush=True)

def row(n):
    a = [U[k][n]-U[k-1][n] for k in range(1,min(K,n)+1)]
    if n > K:
        # Exact one-point Bessel formula from the notes; n < 2(k+1)
        # throughout this tail. Also verify the overlap with Toda at K.
        w = [sq[n][m]*F[n-m] for m in range(n+1)]
        def shoulder(k):
            return sum((-1 if (m-k)%2 else 1)*w[m]*B[2*m-1][m-k]
                       for m in range(k,n+1))
        assert n < 2*(K+1) and shoulder(K) == a[-1]
        a.extend(shoulder(k) for k in range(K+1,n+1))
    assert min(a) > 0 and sum(a) == F[n]
    return a

def window(n):
    s = 1 << 64
    a = isqrt(n*s*s)
    b = a + (a*a != n*s*s)
    c,exact = integer_nthroot(n*s**6,6)
    e = c + (not exact)
    lo,hi = -((5*e-2*a)//s), (2*b+2*e)//s
    assert (lo,hi) == (-((5*c-2*b)//s), (2*a+2*c)//s)
    return max(1,lo), min(n,hi)

S = 1 << 384
up = lambda a,b: -((-a)//b)
den = 10**12
def box(l,h):
    return l*den//S, up(h*den,S)

def check():
    history = Counter()
    certified = {}
    ranked = {0:[],4:[]}
    for n in range(1,N+1):
        a = row(n)
        if n == 8:
            assert a == [1,1429,14337,17557,6105,841,49,1]
        padded = [0]+a+[0]
        Q = []
        for x,y,z in zip(padded,padded[1:],padded[2:]):
            w,v = S*x*z,y*y
            Q.append((w//v,up(w,v)))
        lo,hi = window(n) if n >= 64 else (1,n)
        for d in range(13):
            # Q bounds neighbor product / center square on L^d(a).
            if max(h for l,h in Q) >= S:
                k = max(range(n),key=lambda j:Q[j][1])+1
                stencil = [a[j-1] if 1 <= j <= n else 0
                           for j in range(k-d-1,k+d+2)]
                x = stencil[:]
                for _ in range(d+1):
                    x = [v*v-u*w for u,v,w in zip(x,x[1:],x[2:])]
                print("threshold:", n,k,d+1, "window:", (lo,hi),
                      "inputs:",stencil, "exact value (hex):",hex(x[0]))
                return
            if n >= 64 and d in ranked:
                ranked[d].extend((l,h,n,k) for k,(l,h) in
                                 enumerate(Q[lo-1:hi],lo))
            H = max(h for l,h in Q)
            if 8*H <= 3*S and n not in certified:
                # q' = (q/(1-q))^2 (1-q_left)(1-q_right).
                # On [0,3/8] this is between 0 and 9/25 < 3/8.
                certified[n] = (d,box(max(l for l,h in Q),H))
                history[d] += 1
            if n in certified and (n < 64 or d >= 4):
                break
            R = []
            for j,(l,h) in enumerate(Q):
                if j == 0 or j+1 == n:
                    R.append((0,0))
                else:
                    al,ah = Q[j-1]
                    bl,bh = Q[j+1]
                    R.append((l*l*(S-ah)*(S-bh)//(S*(S-l)**2),
                              up(h*h*(S-al)*(S-bl), S*(S-h)**2)))
            Q = R

    print("All-depth certificates:",len(certified),"of",N,
          "unresolved:",sorted(set(range(1,N+1))-certified.keys()))
    print("Histogram: first certified iterate d -> number of rows:",sorted(history.items()))
    for n in (64,96,128,160,192,224,256,320,384):
        print("n, (d, bounds on max q after d, units 10^-12):",n,certified.get(n))
    if certified:
        D = max(d for d,b in certified.values())
        worst = [n for n,(d,b) in certified.items() if d == D]
        print("Largest entry depth:",D,"first/last n attaining it:",min(worst),max(worst))
    for d,sites in ranked.items():
        l,h,n,k = max(sites,key=lambda x:x[0])
        unique = all(H < l for L,H,i,j in sites if (i,j)!=(n,k))
        print("Window depth, number of sites, minimum at (n,k), unique, margin bounds / 10^12:",
              d+1,len(sites),(n,k),unique,box(S-h,S-l))
check()
```
