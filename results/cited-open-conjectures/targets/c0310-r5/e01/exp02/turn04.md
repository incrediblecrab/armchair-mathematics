```python
from math import factorial, prod, comb
from time import monotonic
import numpy as np
from sympy import isprime

start = monotonic()

def batch_inv(v, p):
    levels = [v]
    while len(v) > 1:
        v = v[::2]*v[1::2] % p
        levels.append(v)
    if int(v[0]) == 0:
        return None
    y = np.array([pow(int(v[0]), -1, p)], dtype=np.int64)
    for v in levels[-2::-1]:
        z = np.empty_like(v)
        z[::2], z[1::2] = y*v[1::2] % p, y*v[::2] % p
        y = z
    return y

def bareiss(a):
    prev = 1
    for i in range(len(a)-1):
        pivot = a[i][i]
        assert pivot != 0
        for j in range(i+1, len(a)):
            for k in range(i+1, len(a)):
                a[j][k], rem = divmod(pivot*a[j][k]-a[j][i]*a[i][k], prev)
                assert rem == 0
        prev = pivot
    return a[-1][-1]

def scan(r, s):
    keys = [(r,(p,),(q,)) for q in range(2,r+1) for p in range(1,q)]
    double = s == 0 and not r % 2
    if double:
        keys.append((r+1,(r,r+1),(r//2,r//2+1)))
    ds = [r*s+L*(L+1)-sum(P)-sum(Q) for L,P,Q in keys]
    N = 1 << (max(ds)//2).bit_length()
    rev = np.array([int(f"{i:0{N.bit_length()-1}b}"[::-1],2) for i in range(N)])
    row = np.repeat(np.arange(len(ds)), [d//2+1 for d in ds])
    k = np.concatenate([np.arange(d//2+1) for d in ds])
    mirror = np.array(ds)[row]-N-k
    aliased = mirror >= 0
    ar, am = row[aliased], mirror[aliased]
    offsets = np.cumsum([0]+[d//2+1 for d in ds])
    bound = factorial(r)*(s+2*r+3)**max(ds)

    def evaluate(p, roots, c):
        t = c*roots % p
        n = s+np.arange(2*r+2)[:,None]
        S = np.ones((len(n),N), dtype=np.int64)
        for h in range(1,s+2*r+2):
            lo = max(0,h-s)
            S[lo:] *= h+(n[lo:]+1-h)*t
            S[lo:] %= p
        C = np.ones((1,N), dtype=np.int64)
        det = np.ones(N, dtype=np.int64)
        last_inv = last_ratio = 0
        for j in range(r+1):
            h = S[0]
            ih = batch_inv(h,p)
            if ih is None:
                return None
            ratio = S[1]*ih % p
            alpha, beta = (ratio-last_ratio) % p, h*last_inv % p
            T = np.empty((j+2,N), dtype=np.int64)
            T[0], T[1:] = 0, C
            T[:-1] -= alpha*C
            if j:
                T[:-2] -= beta*oldC
            T %= p
            if j == r:
                break
            nxt = S[2:]-alpha*S[1:-1]
            if j:
                nxt -= beta*oldS[2:len(S)]
            oldS,S = S,nxt % p
            oldC,C = C,T
            last_inv,last_ratio = ih,ratio
            det = det*h % p

        # The coefficients of (T(x)C(y)-C(x)T(y))/(x-y), times
        # det H_{r-1}, are the adjugate of H_r (Christoffel-Darboux).
        vals = np.empty((len(keys),N),dtype=np.int64)
        Cpad = np.vstack((C,np.zeros_like(C[0])))
        upper = np.zeros_like(C)
        for q in range(r,1,-1):
            cur = T[q+1]*C[:q] - Cpad[q+1]*T[:q]
            cur[1:] += upper[:q-1]
            cur %= p
            lo,hi = comb(q-1,2),comb(q,2)
            signs = 1-2*((q+np.arange(1,q)) % 2)
            vals[lo:hi] = (signs[:,None]*det*cur[1:]) % p
            upper = cur
        if double:
            i = r//2
            vals[-1] = ((C[i]*T[i+1]-C[i+1]*T[i]) % p)*det % p
        return vals

    acc = np.zeros(len(k),dtype=object)
    modulus, pi, primes = 1, (1<<26)//N, 0
    while modulus <= 2*bound:
        if monotonic()-start > 247:
            print("uncertified rank omitted:",r,s,"primes used:",primes, flush=True)
            return False
        pi += 1
        p = pi*N+1
        if not isprime(p):
            continue
        assert (s+2*r+4)*p*p < 2**63
        g = 2
        while True:
            w = pow(g,(p-1)//N,p)
            if pow(w,N//2,p) != 1:
                break
            g += 1
        roots = [1]
        for j in range(1,N):
            roots.append(roots[-1]*w % p)
        roots = np.array(roots,dtype=np.int64)
        for c in range(2,32):
            u = pow(c,N,p)
            if u in (1,p-1):
                continue
            vals = evaluate(p,roots,c)
            if vals is not None:
                break
        else:
            continue
        a = np.ascontiguousarray(vals[:,rev])
        h = 1
        while h < N:
            blocks = a.reshape(len(ds),-1,2*h)
            x = blocks[:,:,:h].copy()
            y = blocks[:,:,h:]*roots[(-np.arange(h)*(N//(2*h))) % N] % p
            blocks[:,:,:h], blocks[:,:,h:] = (x+y) % p, (x-y) % p
            h *= 2
        ic = pow(c,-1,p)
        scales = [pow(N,-1,p)]
        for j in range(1,N):
            scales.append(scales[-1]*ic % p)
        a = a*np.asarray(scales,dtype=np.int64) % p
        # Since D < 2N, a[k] = c_k + u*c_{D-N-k} where aliasing occurs.
        # Palindromicity gives the second equation for these two coefficients.
        v = a[row,k]
        v[aliased] = ((v[aliased] - u*a[ar,am]) % p)*pow(1-u*u,-1,p) % p
        delta = (v-(acc % p).astype(np.int64))*pow(modulus,-1,p) % p
        acc += modulus*delta.astype(object)
        modulus *= p
        primes += 1

    acc[acc > modulus//2] -= modulus
    bad = np.flatnonzero(acc < 0)
    if len(bad):
        j = int(bad[0])
        L,P,Q = keys[row[j]]
        print("NEGATIVE (L,s,P,Q,k,coefficient):", (L,s,P,Q,int(k[j]),acc[j]), flush=True)
        return False

    # Independent integer determinants verify reconstruction at t=1, including
    # a two-interior-hole case, a one-sided case and the double hole if present.
    tests = {keys.index((r,(max(1,r//3),),(max(2,2*r//3),))),
             keys.index((r,(r-2,),(r,))),len(keys)-1}
    for j in tests:
        L,P,Q = keys[j]
        I = [i for i in range(L+1) if i not in P]
        J = [s+i for i in range(L+1) if i not in Q]
        half = acc[offsets[j]:offsets[j+1]].tolist()
        assert 2*sum(half)-(0 if ds[j]%2 else half[-1]) == bareiss(
            [[(i+b+1)**(i+b) for b in J] for i in I])
        if (r,s,P,Q) == (4,0,(2,),(4,)):
            assert (half[5],half[7]) == (212631262,446938726)
    zeros = sum(2*int(np.count_nonzero(acc[offsets[j]:offsets[j+1]] == 0)) -
                int(d % 2 == 0 and acc[offsets[j+1]-1] == 0)
                for j,d in enumerate(ds))
    print("r,s,minors,full coefficients,zeros,negatives,primes,elapsed:",
          (r,s,len(ds),sum(d+1 for d in ds),zeros,0,primes,round(monotonic()-start,1)),
          flush=True)
    return True

for r in [4,*range(15,25),28,30,32,34]:
    if not scan(r,0):
        break
```
