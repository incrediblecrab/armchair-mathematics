```python
from math import comb, factorial, gcd, prod
from functools import reduce
from time import monotonic
import sys
import numpy as np
from sympy import prevprime

sys.set_int_max_str_digits(0)
start = monotonic()

def weights(D, k):
    # For even D, H(v-1,v) = G(v(v-1)), deg G <= D/2.
    # Homogenized Lagrange numerator at (t,1): product of t-x*(1-t)^2.
    assert D % 2 == 0
    s = D//2 + 1
    xs = [v*(v-1) for v in range(1, s+1)]
    P = [1] + [0]*(k+1)
    for x in xs:
        prev = [0] + P[:-1]
        prev2 = [0, 0] + P[:-2]
        P = [b-x*(a-2*b+c) for a,b,c in zip(P,prev,prev2)]
    den = factorial(2*s-1)
    w = []
    for v,x in enumerate(xs,1):
        if not x:
            q = P[k+1]
        else:
            q = last = 0
            for z in P[:k+1]:
                last,q = q, 2*q-last+(q-z)//x
        w.append((-1)**((s-v)%2)*(2*v-1)*comb(2*s-1,s-v)*q)
    g = reduce(gcd, w, den)
    return [z//g for z in w], den//g

def prefix(x,p):
    n = len(x)
    if n == 1:
        return x.copy()
    b = min(32,n)
    z = np.ones(((n+b-1)//b,b), dtype=np.int64)
    z.ravel()[:n] = x
    for j in range(1,b):
        z[:,j] = z[:,j]*z[:,j-1] % p
    if len(z)>1:
        scales = prefix(z[:-1,-1],p)
        z[1:] = z[1:]*scales[:,None] % p
    return z.ravel()[:n]

def det(A,p):
    N = len(A)
    out = np.ones(A.shape[2],dtype=np.int64)
    for i in range(N):
        missing = A[i,i]==0
        if missing.any():
            for j in range(i+1,N):
                swap = missing & (A[j,i]!=0)
                if swap.any():
                    A[i,:,swap],A[j,:,swap] = A[j,:,swap].copy(),A[i,:,swap].copy()
                    out[swap] *= -1
                    missing[swap] = False
        x = A[i,i]
        out = out*x % p
        if i+1<N:
            inv = np.ones_like(x)
            base = x
            e = p-2
            while e:
                if e&1:
                    inv = inv*base % p
                base = base*base % p
                e >>= 1
            L = A[i+1:,i]*inv % p
            A[i+1:,i+1:] = (A[i+1:,i+1:] - L[:,None,:]*A[i,i+1:]) % p
    return out

def cell(x,y):
    # Exact floor to eight significant figures, represented as mantissa * 10^e.
    if not x:
        return (0,0)
    e = len(str(abs(x)))-len(str(y))
    if abs(x)*10**max(-e,0) < y*10**max(e,0):
        e -= 1
    e -= 7
    return x*10**max(-e,0)//(y*10**max(e,0)),e

def run(N):
    Js = [[N+v+N*(v>=N//3)+3*N*(v>=2*N//3) for v in range(N)],
          [8*N//3+v for v in range(N)]]
    D = 11*N*N//3-N
    k = D//4
    assert all(sum(J)+N*(N-1)//2 == D for J in Js)
    w,den = weights(D,k)
    v = np.arange(1,len(w)+1,dtype=np.int64)
    Ts, Bs, Es, Fs, arrays = [],[],[],[],[]
    for J in Js:
        diag = [j+i for i,j in enumerate(J)]
        a = [1]+[0]*k
        for n in diag:
            for h in range(1,n+1):
                b = n+1-h
                a = [b*a[0]]+[b*x+h*y for x,y in zip(a[1:],a)]
        Ts.append(a[k])
        Bs.append(factorial(N)*prod((n+1)**n for n in diag))
        Es.append(prod(factorial(j) for j in J)*
                  prod(J[i]-J[j] for i in range(N) for j in range(i)))
        Fs.append(prod(factorial(n) for n in diag))
        arrays.append(np.arange(N)[:,None]+np.array(J)[None,:])
    ns,look = np.unique(np.stack(arrays),return_inverse=True)
    look = look.reshape(2,N,N)
    lo = (ns[:,None]+1)*(v-1)
    hi = lo+ns[:,None]
    top = int(hi.max())
    seq = np.arange(1,top+1,dtype=np.int64)
    X = [0,0]
    M,p,count = 1,2**30,0
    while M <= 2*max(Bs):
        if monotonic()-start > 260:
            print("incomplete N",N,"primes computed",count,flush=True)
            return False
        p = int(prevprime(p))
        assert p>max(D+1,top)
        W = np.array([z%p for z in w],dtype=np.int64)
        iden = pow(den,-1,p)
        fac = np.empty(top+1,dtype=np.int64)
        fac[0] = 1
        fac[1:] = prefix(seq,p)
        ifac = np.empty_like(fac)
        ifac[top] = pow(int(fac[top]),-1,p)
        ifac[top-1::-1] = prefix(seq[::-1],p)*ifac[top] % p
        f = fac[hi]*ifac[lo] % p
        im = pow(M,-1,p)
        for u in range(2):
            A = f[look[u]]
            if count == 0:
                tv = np.ones(len(w),dtype=np.int64)
                for i in range(N):
                    tv = tv*A[i,i] % p
                assert int((W*tv % p).sum())*iden % p == Ts[u]%p
            H = det(A,p)
            assert int(H[0]) == Es[u]%p
            residue = int((W*H % p).sum())*iden % p
            X[u] += M*((residue-X[u])*im % p)
        M *= p
        count += 1
    C = [x if 2*x<=M else x-M for x in X]
    assert all(abs(c)<=b for c,b in zip(C,Bs))
    if N==3:
        assert C == [1334455250267352673378380639744,18775775993267659163452416]
    for u,name in enumerate(("three-block","matched")):
        print(name,"N,D,k",N,D,k,"primes",count,"sign",(C[u]>0)-(C[u]<0),
              "C cell",cell(C[u],1),"C mod 10^18+3",C[u]%(10**18+3),
              "C/T cell",cell(C[u],Ts[u]),
              "shoulder/edge cell",cell(C[u]*Fs[u],Ts[u]*Es[u]),flush=True)
        if C[u]<0:
            print("NEGATIVE J",Js[u],"C",C[u],flush=True)
            return False
    if min(C)>0:
        print("normalized block/matched cell",cell(C[0]*Ts[1],Ts[0]*C[1]),
              "elapsed",round(monotonic()-start,1),flush=True)
    return True

for N in (3,24,27,30):
    if not run(N):
        break
```
