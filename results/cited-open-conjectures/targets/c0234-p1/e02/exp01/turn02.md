```python
import time
import numpy as np

U = np.uint64

def arithmetic(q):
    if q == 4:
        mul = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
        return lambda x,y: x ^ y, lambda x,y: mul[x][y], lambda x: x
    return lambda x,y: (x+y)%5, lambda x,y: x*y%5, lambda x: (-x)%5

def direct(e, left, d, ops):
    add, mul, neg = ops
    l, r = e
    k = len(l)-1
    if left:
        x = add(l[0], d)
        l = [x, add(mul(r[0], x), neg(r[2]))] + [0]*(k-1)
    else:
        r = [add(r[0], d), 0] + [0]*(k-1)
    for i in range(2,k+1):
        rhs = mul(r[0], l[i-2]) if i%4 >= 2 else mul(l[0], r[i-2])
        if left:
            l[i] = add(rhs, neg(r[i]))
        else:
            r[i] = add(rhs, neg(l[i]))
        assert add(l[i],r[i]) == rhs
    assert l[1] == l[2] and r[1] == 0
    return l,r

def digits(lo, hi, n, q):
    rank = np.arange(lo, hi, dtype=U)
    tail = []
    for _ in range(n-2):
        tail.append(rank % U(q-1) + U(1))
        rank = rank // U(q-1)
    assert not np.any(rank)
    ones = np.ones(hi-lo, dtype=U)
    return [ones,ones]+tail[::-1]

def packed(q):
    bits = 2 if q == 4 else 4
    one = U(sum(1 << i for i in range(0,64,bits)))
    if q == 4:
        def fma(x,d,y):
            ay = ((y & one) << U(1)) ^ (((y >> U(1)) & one)*U(3))
            return x ^ (y & (U(0)-(d & U(1)))) ^ (ay & (U(0)-(d >> U(1))))
    else:
        def fma(x,d,y):
            # Each nibble of s lies in [0,14]; 4 == -1 modulo 5.
            prod = np.minimum(d,U(5)-d)*y
            s = x + np.where(d >= U(3), U(10)*one-prod, prod)
            v = U(5)*one + (s & (U(3)*one)) - ((s >> U(2)) & (U(3)*one))
            return v - U(5)*(((v+U(3)*one) >> U(3)) & one)
    return bits, fma

def endpoint(w, first_left, n, q, pack):
    bits,fma = pack
    k = 2*n-4
    s = k//4
    cuts = (s+1,s+2,s+1,s+1) if k%4 == 0 else (s+2,s+2,s+1,s+2)
    assert max(cuts)*bits <= 64
    ma,mc,mb,md = [U((1 << (bits*c))-1) for c in cuts]
    A = np.ones_like(w[0]); C = np.zeros_like(A)
    B = np.zeros_like(A); D = np.ones_like(A)
    for i,d in enumerate(w):
        if first_left != bool(i%2):
            B = fma(B,d,A) & mb
            D = fma(D,d,C) & md
        else:
            A = fma(A,d,B << U(bits)) & ma
            C = fma(C,d,D << U(bits)) & mc
    return A,C,B,D

def fingerprint(E):
    a,c,b,d = E
    return ((a*U(11400714819323198485)) ^ (c*U(14029467366897019727))
          ^ (b*U(1609587929392839161)) ^ (d*U(9650029242287828579)))

def certify(n,q,w,z):
    k = 2*n-4
    zero = ([0]*(k+1), [0]*(k+1))
    ops = arithmetic(q)
    def walk(word,first):
        e = zero
        for i,d in enumerate(word):
            e = direct(e,first != bool(i%2),d,ops)
        return e
    assert walk(w,True) == walk(z,False)
    circuit = w+[ops[2](d) for d in reversed(z)]
    e = zero
    vertices = set()
    for i,d in enumerate(circuit):
        assert 0 < d < q
        left = i%2 == 0
        vertices.add((left,tuple(e[1] if left else e[0])))
        e = direct(e,left,d,ops)
    assert e == zero and len(vertices) == 2*n
    print(f"HIT q={q} n={n} k={k} vertices={len(vertices)} final=zero word="
          + ''.join(map(str,circuit)), flush=True)

def search(n,q,limit,deadline):
    ops = arithmetic(q)
    mul = ops[1]
    inv = [0]+[next(b for b in range(1,q) if mul(a,b)==1) for a in range(1,q)]
    pack = packed(q)
    _,fma = pack
    # Compare independently generated exact endpoint sets in chunks.
    # Prioritize L words beginning 1,1 and R words ending in reciprocal
    # scales. No disjoint-chunk result is treated as global emptiness.
    stop = min((q-1)**(n-2),limit)
    for lo in range(0,stop,8192):
        if time.monotonic() > deadline:
            return False
        hi = min(stop,lo+8192)
        w = digits(lo,hi,n,q)
        L = endpoint(w,True,n,q,pack)
        R = endpoint(w[::-1],False,n,q,pack)
        h = fingerprint(L)
        perm = np.argsort(h)
        hs = h[perm]
        zeros = np.zeros_like(h)
        for t in range(1,q):
            # Scaling all R increments by t and all L increments by 1/t
            # leaves A,D fixed and scales C,B by t,1/t respectively.
            Rt = (R[0], fma(zeros,np.full_like(h,t),R[1]),
                  fma(zeros,np.full_like(h,inv[t]),R[2]), R[3])
            hr = fingerprint(Rt)
            pos = np.searchsorted(hs,hr)
            for j in np.flatnonzero(hs[np.minimum(pos,len(hs)-1)] == hr):
                for i in perm[pos[j]:np.searchsorted(hs,hr[j],side="right")]:
                    if all(x[i] == y[j] for x,y in zip(L,Rt)):
                        a = [int(d[i]) for d in w]
                        b = [mul(int(d[j]),t if s%2==0 else inv[t])
                             for s,d in enumerate(w[::-1])]
                        certify(n,q,a,b)
                        return True
    print(f"PARTIAL q={q} n={n} normalized tails/side={stop}; no global count",flush=True)
    return True

deadline = time.monotonic()+265
for n in range(14,24):
    for q in (4,5):
        if not search(n,q,1<<20,deadline):
            print("Time budget reached at",n,q,flush=True)
            raise SystemExit
```
