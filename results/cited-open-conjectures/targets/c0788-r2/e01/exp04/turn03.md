```python
from math import gcd
from collections import Counter

def rot(x, k, n, mask):
    k %= n
    return ((x << k) & mask) | (x >> (n-k))

def two_rows(n, g, b, d):
    # Work modulo <(2,0)>. Test whether the four labels are two cosets
    # of an order-two subgroup with generating difference in the quotient.
    m = n//2
    F = {(0,0), (0,g), (1,b), (1,(b+d)%n)}
    for t in ((1,0),(0,m),(1,m)):
        if t not in F or any((x^t[0],(y+t[1])%n) not in F for x,y in F):
            continue
        u = next(v for v in F if v != (0,0) and v != t)
        order = n
        for k in range(1,n):
            v = ((k*u[0])%2,(k*u[1])%n)
            if v == (0,0) or v == t:
                order = k
                break
        if order == n:
            return True
    return False

def search(n):
    m = n//2
    mask = (1<<n)-1
    targets = sum(1<<j for j in range(2,n,2))
    gs = Counter(gcd(u,n) for u in range(1,n,2))
    ss = sorted(range(0,n+1,2),key=lambda s:abs(s-m))
    base = need = exotic = 0
    for g,mul in gs.items():
        imasks = {}
        for q in range(n+1):
            all_i = partial_i = 0
            for i in range(max(0,q-m),min(m,q)+1):
                bit = 1 << (g*i%n)
                all_i |= bit
                if i not in (0,m) or q-i not in (0,m):
                    partial_i |= bit
            imasks[q] = all_i,partial_i
        for d in range(1,n,2):
            def sums(s,e):
                q = n-s-e
                if q < 0:
                    return 0
                all_i,partial_i = imasks[q]
                R = 0
                for j in range(max(0,s-m),min(m,s)+1):
                    # An even m can make two complete fibres pass the
                    # projected test but fail the horizontal test. Require
                    # at least one partially occupied full-length fibre.
                    I = all_i if j not in (0,m) or s-j not in (0,m) else partial_i
                    R |= rot(I,d*j,n,mask)
                    if R == mask:
                        break
                return R
            rem = list(range(0,n,2))
            for s in ss:
                R = sums(s,0)
                rem = [b for b in rem if not (R >> ((-s*b)%n)) & 1]
                if not rem:
                    break
            base += mul*m
            need += mul*len(rem)
            exotic += mul*sum(not two_rows(n,g,b,d) for b in rem)
            if not rem:
                continue
            missing = {b:targets for b in rem}
            for s in ss:
                R = sums(s,1)
                for b in list(missing):
                    missing[b] &= ~rot(R,s*b,n,mask)
                    if not missing[b]:
                        del missing[b]
                if not missing:
                    break
            if missing:
                b,T = next(iter(missing.items()))
                z = (1-(T & -T).bit_length())%n
                h = (0,g,b,(b+d)%n,z)
                # Independent exact certificate by count enumeration.
                valid = [0,0]
                for e in (0,1):
                    for s in range(0,n-e+1,2):
                        q = n-e-s
                        for j in range(max(0,s-m),min(m,s)+1):
                            v = -s*b-d*j-e*z
                            if v%g:
                                continue
                            lo,hi = max(0,q-m),min(m,q)
                            step = n//g
                            for i in range(lo+(v//g-lo)%step,hi+1,step):
                                K = (q-i,i,s-j,j,e)
                                W = sum(k*(l-k) for k,l in zip(K,(m,m,m,m,1)))
                                B = sum(k*(k-1)//2 for k in K)
                                valid[e] += ((-s//2-B)%m <= W)
                assert valid == [0,0]
                print("COUNTEREXAMPLE:",n,(m,m,m,m,1),(0,0,1,1,0),h,valid,flush=True)
                return None
    assert base == m**3
    return (base,need,exotic,base*(m-1))

primes = [p for p in range(2,200) if all(p%i for i in range(2,int(p**0.5)+1))]
orders = sorted(set(range(4,202,2)) | {2*p for p in primes} |
                {2*p*q for p in primes for q in primes if p<=q<=23 and 2*p*q<=800})
rows = []
for n in orders:
    r = search(n)
    if r is None:
        break
    rows.append(r)
    if n in (8,12,30,42,100,154,200,398,442) or n==orders[-1]:
        print("n,bases,need_singleton,noncanonical_among_those,extensions:",n,*r,flush=True)
else:
    print("orders:",orders)
    print("total bases,need_singleton,noncanonical_among_those,extensions:",
          *map(sum,zip(*rows)))
    print("counterexamples: 0")
```
