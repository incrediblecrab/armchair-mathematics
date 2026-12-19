```python
from math import factorial, comb, lcm
from fractions import Fraction
from itertools import groupby

N, M = 520, 262
fac = [factorial(u) for u in range(M+1)]
F = [fac.copy() for _ in range(M+1)]
F[0] = [1] + [0]*M
F[1] = [1]*(M+1)

# Gessel's Toeplitz determinants satisfy
# F_{k+1}(z) F_{k-1}(z) = F_k(z)(z F_k'(z))' - z F_k'(z)^2,
# with coefficient normalization F[k][u]/(u!)^2.
for u in range(3, M+1):
    q = u-1
    C = [comb(q,a) for a in range(q+1)]
    W = [v*v for v in C]
    V = [(a,(C[a]-C[a-1])**2) for a in range(1,(u+1)//2)]
    for k in range(2,u):
        p, f, v = F[k+1], F[k], F[k-1]
        f[u] = (sum(w*p[a]*v[q-a] for a,w in enumerate(W))
                - sum(w*f[a]*f[u-a] for a,w in V))

H = [[0]+[F[k][u]-F[k-1][u] for k in range(1,u+1)]
     for u in range(1,M+1)]
H.insert(0,[1])
for u in range(1,M+1):
    assert min(H[u][1:]) > 0 and sum(H[u]) == fac[u]
    assert sum(H[u][:3]) == comb(2*u,u)//(u+1)
    assert H[u][-1] == 1
assert H[8] == [0,1,1429,14337,17557,6105,841,49,1]
print("Exact rows verified through", M, flush=True)

b = [Fraction(0),Fraction(1)]
for j in range(1,N):
    b.append(b[j]*(N-j)/(j+1)**2)
L = [max(Fraction(2*j-1),Fraction((N+1)*j*j,N+j*j)) for j in range(N+1)]
p = [v.numerator for v in L]
d = [v.denominator for v in L]
blocks = {}
for hi in list(range(16,N,16))+[N]:
    D = lcm(*(b[j].denominator*d[j] for j in range(1,hi+1)))
    blocks[hi] = (D,[0]+[D//(b[j].denominator*d[j])*b[j].numerator
                            for j in range(1,hi+1)])

def runs(xs):
    return [(g[0],g[-1]) for _,v in groupby(enumerate(xs),lambda v:v[1]-v[0])
            for g in [[x for _,x in v]]]

badrows, first = {}, None
positive = zero = negative = gooddegrees = baddegrees = 0
for m in range(18,M+1):
    s = m-1
    h = H[s]
    Q = [0]+[H[m][i]-h[i-1] for i in range(1,m+1)]
    assert Q[m] == 0
    failed = []
    for t in range(22,2*m-3):
        hi = min(N, ((t-2)//16+1)*16)
        D,W = blocks[hi]
        S = 0
        bad = False
        lo = max(1,t-s)
        for k in range(t-1,lo-1,-1):
            i = t-k
            S += W[k]*(p[k]*h[i]-d[k]*Q[i])
            if S < 0:
                negative += 1
                bad = True
                if first is None:
                    first = (m,t,k,Fraction(S,D))
                    print("FIRST FAILED SUFFIX (m,t,k,value)",first,flush=True)
            elif S:
                positive += 1
            else:
                zero += 1
        if S < 0: negative += lo-1
        elif S: positive += lo-1
        else: zero += lo-1
        if bad:
            failed.append(t)
            baddegrees += 1
        else:
            gooddegrees += 1
    if failed:
        badrows[m] = failed
    if m%40 == 0 or m == M:
        print("through",m,"degrees pass/fail",gooddegrees,baddegrees,
              "suffix +/-/0",positive,negative,zero,flush=True)
assert positive+negative+zero == sum(t-1 for m in range(18,M+1)
                                     for t in range(22,2*m-3))
print("all-degree certified m intervals",runs([m for m in range(18,M+1) if m not in badrows]))
for m in sorted(set(list(badrows)[:3]+[50,75,100,125,150,175,200,225,250,262])):
    if m in badrows:
        print("failed degree intervals at",m,runs(badrows[m]))
```
