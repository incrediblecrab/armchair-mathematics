```python
from math import comb, factorial
from time import monotonic
import numpy as np
from sympy import isprime

# By Theorem 4.1, grouping by the final interval of corank j gives
# h_n = 1 + sum_{j>=2} [n:j]_p h_{n-j} (x+...+x^(j-1)),
# where p=1/q and h_n=p^binom(n,2) H_n(1/p,x).
# Its coefficients in (p,x) are nonnegative, with total h_n(1,1)=n!.
def symbolic_rows(limit):
    width = factorial(limit).bit_length()+1
    mask = (1 << width)-1
    H, row = [[1]], [1]
    for n in range(1,limit+1):
        row = [1]+[row[j-1]+(row[j] << (width*j)) for j in range(1,n)]+[1]
        h = [1]+[0]*(n-1)
        for j in range(2,n+1):
            for k, v in enumerate(H[n-j]):
                a = row[j]*v
                for l in range(1,j):
                    h[k+l] += a
        H.append(h)
        if n < 17:
            continue
        def digits(v):
            a = []
            while v:
                a.append(v & mask)
                v >>= width
            return a
        rem = [digits(v) for v in h]
        assert sum(map(sum,rem)) == factorial(n) and rem == rem[::-1]
        L = max(map(len,rem))
        rem = [a+[0]*(L-len(a)) for a in rem]
        B = []
        for i in range((n-1)//2+1):
            a = rem[i].copy()
            assert a[:i] == [0]*i and a[i]>0 and min(a)>=0
            b = a[i:]
            while b[-1] == 0:
                b.pop()
            B.append(b)
            for k in range(n-2*i):
                c = comb(n-1-2*i,k)
                rem[i+k] = [w-c*v for w,v in zip(rem[i+k],a)]
        assert not any(map(any,rem)) and B[0] == [1]
        yield n,B

# Exact discriminant by modular evaluation at roots of unity and CRT.
# At each evaluation point its value is the determinant of the Newton
# power-sum matrix of F(y)=sum B_i(p)y^(d-i), which is monic.
def ntt(a, rev, wp, P):
    N = len(rev)
    a = np.ascontiguousarray(a[:,rev])
    for k in range(1,N.bit_length()):
        m = 1 << k
        v = a.reshape(-1,N//m,m)
        l = v[:,:,:m//2].copy()
        t = (v[:,:,m//2:]*wp[0:N//2:N//m]) % P
        v[:,:,:m//2] = (l+t) % P
        v[:,:,m//2:] = (l-t) % P
    return a

def inverse_vec(a,P):
    v, b, e = np.ones_like(a), a, P-2
    while e:
        if e & 1:
            v = (v*b)%P
        b = (b*b)%P
        e >>= 1
    return v

def disc_samples(f,P):
    d,N = len(f)-1,f.shape[1]
    s = [np.full(N,d,dtype=np.int64)]
    for k in range(1,2*d-1):
        v = k*f[k] if k<=d else np.zeros(N,dtype=np.int64)
        for j in range(1,min(d,k-1)+1):
            v = (v+f[j]*s[k-j])%P
        s.append((-v)%P)
    M = np.stack([s[i+j] for i in range(d) for j in range(d)]).reshape(d,d,N)
    det = np.ones(N,dtype=np.int64)
    for k in range(d):
        for j in range(k+1,d):
            bad = (M[k,k]==0) & (M[j,k]!=0)
            if np.any(bad):
                a, b = M[k,k:],M[j,k:]
                tmp = a[:,bad].copy()
                a[:,bad], b[:,bad] = b[:,bad],tmp
                det[bad] *= -1
        piv = M[k,k]
        det = (det*piv)%P
        if k+1<d:
            v = (M[k+1:,k]*inverse_vec(piv,P))%P
            M[k+1:,k+1:] = (M[k+1:,k+1:]-v[:,None,:]*M[k,k+1:])%P
    return det

def discriminant(B):
    d = len(B)-1
    M = max(map(len,B))-1
    deg_bound = (2*d-2)*M
    A = max(map(sum,B))
    coeff_bound = factorial(2*d-1)*A**(d-1)*(d*A)**d
    N = 1 << deg_bound.bit_length()
    rev = np.array([int(format(j,'0%db'%(N.bit_length()-1))[::-1],2) for j in range(N)])
    D,mod,k,used = [0]*(deg_bound+1),1,(1<<29)//N,0
    while mod <= 2*coeff_bound:
        k += 1
        P = k*N+1
        if not isprime(P):
            continue
        assert P < (1<<30)
        for g in range(2,P):
            root = pow(g,k,P)
            if pow(root,N//2,P)!=1:
                break
        w = [1]
        for j in range(1,N):
            w.append(w[-1]*root%P)
        wp = np.array(w,dtype=np.int64)
        a = np.zeros((d+1,N),dtype=np.int64)
        for i,b in enumerate(B):
            a[i,:len(b)] = [c%P for c in b]
        vals = disc_samples(ntt(a,rev,wp,P),P)
        res = (ntt(vals[None,:],rev,np.r_[wp[0],wp[:0:-1]],P)[0]*pow(N,-1,P))%P
        assert not np.any(res[deg_bound+1:])
        inv = pow(mod,-1,P)
        D = [v+mod*((int(c)-v)*inv%P) for v,c in zip(D,res)]
        mod *= P
        used += 1
    D = [v if 2*v<=mod else v-mod for v in D]
    assert max(map(abs,D))<=coeff_bound
    while D and D[-1]==0:
        D.pop()
    assert D
    return D,used

def var(a):
    s = [v>0 for v in a if v]
    return sum(i!=j for i,j in zip(s,s[1:]))

start = monotonic()
for n,B in symbolic_rows(32):
    D,mods = discriminant(B)
    v = var(D)
    if v == 0:
        assert D[0]>0
        print("r,d,deg disc,CRT primes =", n,len(B)-1,len(D)-1,mods,
              "; disc has positive constant and zero sign changes on p>0;",
              "negative roots at q=2 from specialized Sturm =", (n-1)//2,
              "; seconds",round(monotonic()-start,1),flush=True)
    else:
        E = []
        for c in D:
            E = [2*v+w for v,w in zip(E+[0],[0]+E)]
            E[0] += c
        print("r,d,deg disc,CRT primes =", n,len(B)-1,len(D)-1,mods,
              "; sign changes before/after q=2 shift =",v,var(E),
              "; sign at endpoint =",(E[0]>0)-(E[0]<0),
              "; seconds",round(monotonic()-start,1),flush=True)
        if var(E) or not E[0]:
            from sympy import Poly, Symbol
            P = Poly.from_list(E[::-1],Symbol("s"),domain="ZZ")
            print("exceptional q-2 isolators:",P.intervals(inf=0),flush=True)
            break
    if monotonic()-start>165:
        break
```
