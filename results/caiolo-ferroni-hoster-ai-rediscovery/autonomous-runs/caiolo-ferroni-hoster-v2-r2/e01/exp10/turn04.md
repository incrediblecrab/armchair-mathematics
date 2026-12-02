```python
from fractions import Fraction as F
from math import comb, prod

def kernel(q, N):
    H, K, row = [[1]], [None, [1]], [1]
    for n in range(1, N+1):
        row = [1] + [row[d-1]+q**d*row[d] for d in range(1,n)] + [1]
        if n > 1:
            a = K[-1]
            K.append([-u+v*q**(n-1) for u,v in zip(a+[0],[0]+a)])
        h = [0]*n
        for d in range(1,n+1):
            for i,c in enumerate(K[d]):
                for j,v in enumerate(H[n-d]):
                    h[i+j] += row[d]*c*v
        assert h == h[::-1] and h[0] == q**comb(n,2)
        H.append(h)
    return H

def word_totals(weights,N):
    # f_i counts words starting at i. The next f_i / w_i is the
    # consecutive window f_i,...,f_{m-1},x*f_0,...,x*f_i.
    f = [[w] for w in weights]
    T = [[1]]
    for n in range(1,N+1):
        total = [sum(col) for col in zip(*f)] if f else [0]*n
        T.append(total)
        left = [0]*n
        nf = []
        for w,fi in zip(weights,f):
            right = [u-v for u,v in zip(total,left)]
            left = [u+v for u,v in zip(left,fi)]
            nf.append([w*(u+v) for u,v in zip(right+[0],[0]+left)])
        f = nf

    # Independently check (D(z)-xD(xz))*T(z)=(1-x)*D(xz),
    # D(z)=prod_i(1-w_i*z), after cancelling 1-x.
    D = [1]
    for w in weights:
        D = [u-w*v for u,v in zip(D+[0],[0]+D)]
    for n in range(1,N+1):
        p = T[n]+[0]
        for d in range(1,min(n,len(D)-1)+1):
            for j,c in enumerate(T[n-d]):
                for k in range(d+1):
                    p[j+k] += D[d]*c
        assert p == [0]*n+[D[n] if n<len(D) else 0]
    return T

N = 16
for q in (2,3,4,5,7,8,9):
    H = kernel(q,N)
    # Integer weights below are q^m times b_i=(1-1/q)q^(-i).
    W = [word_totals([(q-1)*q**(m-1-i) for i in range(m)],N)
         for m in range(N+1)]
    t = [F(1,q**m) for m in range(N+1)]
    fac = 1
    for n in range(1,N+1):
        # [z^k]D_m for weights b_i is polynomial in t=q^-m of degree
        # <= k by the finite q-binomial theorem. The GF identity above
        # transfers the same bound to [z^n]T_m, so t=0 is the exact limit.
        interp = [prod(-t[j]/(t[i]-t[j]) for j in range(n+1) if j!=i)
                  * t[i]**n for i in range(n+1)]
        fac *= (q**n-1)//(q-1)
        h = [fac*sum(interp[i]*W[i][n][k] for i in range(n+1))
             for k in range(n)]
        assert h == H[n], (q,n)
    print("q =",q,": finite-word GF and exact infinite-word limit agree with kernel, ranks 1..",N)
    if q == 2:
        print("rank 5 H ascending:", H[5])
```
