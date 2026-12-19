```python
from math import factorial
from time import monotonic
import numpy as np
from sympy import isprime

R = 44
start = monotonic()
spec, bounds, acc = {}, {}, {}
for r in range(2, R + 1):
    k0 = r*(r-1)//2 - 1
    ks = [k for k in range(k0-2, k0+4) if 0 <= k <= r*r-r+1]
    kd = list(range(r*r//2-2, r*r//2+3)) if r % 2 == 0 else []
    keys = [(r,(p,),(r,),k,r*r-p) for k in ks for p in range(1,r)]
    keys += [(r+1,(r,r+1),(r//2,r//2+1),k,r*r) for k in kd]
    spec[r] = ks, kd, keys
    bounds[r] = factorial(r)*(2*r+3)**(r*r)
    acc[r] = np.zeros(len(keys), dtype=object)

# Only individual middle coefficients are requested. No other degree in
# [0,D] is congruent to k modulo N if N > max(k,D-k).
N = 1 << max(max(k,D-k) for _,_,keys in spec.values()
             for _,_,_,k,D in keys).bit_length()
idx = np.arange(N)
ix = {r: [(-np.asarray(K, dtype=np.int64)[:,None]*idx) % N for K in (ks,kd)]
      for r,(ks,kd,_) in spec.items()}

def batch_inverse(x, p):
    levels = [x]
    while len(levels[-1]) > 1:
        v = levels[-1]
        levels.append(v[::2]*v[1::2] % p)
    root = int(levels[-1][0])
    if not root:
        return None
    y = np.array([pow(root,-1,p)], dtype=np.int64)
    for v in levels[-2::-1]:
        z = np.empty_like(v)
        z[::2], z[1::2] = y*v[1::2] % p, y*v[::2] % p
        y = z
    return y

def evaluate(p, roots, c, active):
    t = c*roots % p
    nmax = 2*R+1
    ns = np.arange(nmax+1)[:,None]
    S = np.ones((nmax+1,N), dtype=np.int64)
    for h in range(1,nmax+1):
        S[h:] *= h + (ns[h:]+1-h)*t
        S[h:] %= p

    # C_r contains coefficients of the monic moment-orthogonal polynomial.
    # A^{-1}=C^T diag(1/h_j) C. For the last one or two columns, Jacobi's
    # complementary minors therefore need only C_r and C_{r+1}.
    C = np.ones((1,N), dtype=np.int64)
    oldC = oldS = None
    invprev = prev_ratio = 0
    det = np.ones(N, dtype=np.int64)
    output = {}
    invN = pow(N,-1,p)
    for r in range(R+1):
        h = S[0]
        inv = batch_inverse(h,p)
        if inv is None:
            return None
        ratio = S[1]*inv % p
        alpha = (ratio-prev_ratio) % p
        beta = h*invprev % p
        newC = np.empty((r+2,N), dtype=np.int64)
        newC[0] = 0
        newC[1:] = C
        newC[:-1] -= alpha*C
        if r:
            newC[:r] -= beta*oldC
        newC %= p
        if r in active:
            ks,kd,_ = spec[r]
            W = roots[ix[r][0]]
            scale = np.array([pow(c,-k,p)*invN % p for k in ks])
            signs = (1-2*((r+np.arange(1,r)) % 2))
            v = (W @ ((C[1:r]*det % p).T)) % p
            singles = ((v*scale[:,None] % p)*signs % p).ravel()
            if kd:
                j = r//2
                d = (C[j]*newC[j+1]-C[j+1]*newC[j]) % p
                sign = (-1)**(r+(r+1)+j+(j+1))
                d = sign*d*det % p
                scale = np.array([pow(c,-k,p)*invN % p for k in kd])
                doubles = (roots[ix[r][1]] @ d) % p * scale % p
                output[r] = np.concatenate((singles,doubles))
            else:
                output[r] = singles
        if r < R:
            # S[j-r] = moment functional applied to x^j C_r(x).
            nxt = S[2:] - alpha*S[1:-1]
            if r:
                nxt -= beta*oldS[2:len(S)]
            oldS,S = S,nxt % p
            oldC,C = C,newC
            det = det*h % p
            invprev,prev_ratio = inv,ratio
    return output

def run():
    active = set(spec)
    modulus = 1
    pi = (1 << 26)//N
    primes = coefficients = zero = singles = doubles = 0
    larger_centre = centre_tests = 0
    maxr = 0
    while active and monotonic()-start < 243:
        pi += 1
        p = pi*N+1
        if not isprime(p):
            continue
        assert N*p*p < 2**63 and (2*R+4)*p*p < 2**63
        g = 2
        while True:
            w = pow(g,(p-1)//N,p)
            if pow(w,N//2,p) != 1:
                break
            g += 1
        roots = [1]
        for _ in range(1,N):
            roots.append(roots[-1]*w % p)
        roots = np.array(roots,dtype=np.int64)
        c = 2
        while True:
            data = evaluate(p,roots,c,active)
            if data is not None:
                break
            c += 1
            if c > 25:
                break
        if data is None:
            continue
        im = pow(modulus,-1,p)
        newmod = modulus*p
        primes += 1
        for r in sorted(active):
            a = acc[r]
            step = ((data[r]-(a % p).astype(np.int64))*im) % p
            a += modulus*step.astype(object)
            if newmod <= 2*bounds[r]:
                continue
            a[a > newmod//2] -= newmod
            ks,kd,keys = spec[r]
            table = {}
            for (L,P,Q,k,D),v in zip(keys,a.tolist()):
                if v < 0:
                    print("NEGATIVE (L,s,P,Q,k,coefficient):", (L,0,P,Q,k,v), flush=True)
                    return
                table[P,Q,k] = v
                zero += v == 0
            singles += r-1
            doubles += bool(kd)
            coefficients += len(a)
            if r == 2:
                assert [table[(1,),(2,),k] for k in range(4)] == [4,19,19,4]
            if r == 4:
                assert table[(2,),(4,),5] == 212631262
                assert table[(2,),(4,),7] == 446938726
                assert table[(4,5),(2,3),8] == 174505879430
            targets = []
            if r >= 3:
                targets.append(((r-2,),(r,),r*(r-1)//2+1))
            if kd:
                targets.append(((r,r+1),(r//2,r//2+1),r*r//2))
            for P,Q,k in targets:
                centre_tests += 1
                larger_centre += table[P,Q,k] > table[P,Q,k-1]
            if r == 8:
                print("r=8 exact targeted coefficients:",
                      [(P,Q,k,table[P,Q,k]) for P,Q,k in
                       [((6,),(8,),27),((6,),(8,),29),((8,9),(4,5),32)]], flush=True)
            active.remove(r)
            maxr = r
            if r in (16,24,32,40,44):
                print("certified through r =", r, "seconds =", round(monotonic()-start,1), flush=True)
        modulus = newmod
    print("r_max,single minors,double minors,target coefficients,zeros,negatives,"
          "centres strictly above neighbour,centres tested,N,primes:",
          (maxr,singles,doubles,coefficients,zero,0,larger_centre,centre_tests,N,primes),
          flush=True)

run()
```
