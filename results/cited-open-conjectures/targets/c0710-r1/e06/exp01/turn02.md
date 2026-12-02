```python
from itertools import combinations
from functools import lru_cache
from math import gcd
from sympy import factorint, primerange

# The most frequent symmetric sextets from the mask sample, in coverage order.
patterns = [
 (0,3,8,14,19,22),(0,2,10,17,25,27),(0,2,7,21,26,28),
 (0,2,3,23,24,26),(0,7,11,16,20,27),(0,2,6,11,15,17),
 (0,1,11,16,26,27),(0,5,12,15,22,27),(0,3,12,16,25,28),
 (0,1,4,24,27,28),(0,3,8,18,23,26),(0,2,7,17,22,24),
 (0,6,11,13,18,24),(0,6,8,19,21,27),(0,1,6,21,26,27),
 (0,5,9,12,16,21),(0,1,13,14,26,27),(0,1,4,20,23,24),
 (0,1,6,17,22,23),(0,2,10,12,20,22),(0,1,5,16,20,21)
]

def insert(basis, x):
    while x:
        k = x.bit_length()-1
        if k not in basis:
            basis[k] = x
            return
        x ^= basis[k]

@lru_cache(maxsize=100000)
def loc(n,p):
    assert n != 0
    v = 0
    while n % p == 0:
        n //= p
        v ^= 1
    if p == 2:
        # Modulo 8 the unit representatives 1,3,5,7 form a Klein four.
        return v | ({1:0,3:1,5:2,7:3}[n % 8] << 1)
    return v | (int(pow(n % p,(p-1)//2,p) != 1) << 1)

def jac_factor(e):
    e = tuple(sorted(e))
    dif = [v-u for u,v in combinations(e,2)]
    S = sorted({2}.union(*(factorint(d).keys() for d in dif)))
    S = [int(p) for p in S]
    G = [-1]+S
    n = len(G)
    rows = {}
    # At the real place x >= e[0] for every point, including in the
    # squareclass convention at a branch. Thus component zero is positive.
    insert(rows,1)
    skipped = []
    increments = []
    for p in S:
        L = 3 if p == 2 else 2
        B = {}
        # The Kummer image of (e_j,0) uses f'(e_j) in its zero slot.
        for j in range(3):
            a = [e[j]-r for r in e]
            a[j] = a[(j+1)%3]*a[(j+2)%3]
            insert(B,loc(a[0],p) | (loc(a[1],p)<<L))

        # Construct actual local points. Full image dimension is L because
        # |E(Q_p)/2E(Q_p)| = |E[2](Q_p)| / |2|_p. Never impose a
        # restriction from an undersized image.
        vmax = 0
        for d in dif:
            k = 0
            while d % p == 0:
                d //= p
                k += 1
            vmax = max(vmax,k)
        for k in range(-2,vmax+5):
            if len(B) == L:
                break
            den = p**max(-k,0)
            step = p**max(k,0)
            dc = loc(den,p)
            for r in e:
                if len(B) == L:
                    break
                for u in range(-max(9,p),max(9,p)+1):
                    if u % p == 0:
                        continue
                    a = [den*(r-h)+u*step for h in e]
                    if 0 in a:
                        continue
                    h,i,j = (loc(v,p)^dc for v in a)
                    if h^i^j == 0:
                        insert(B,h | (i<<L))
                        if len(B) == L:
                            break
        if len(B) != L:
            skipped.append(p)
            continue
        old = len(rows)
        cols = [loc(v,p) for v in G]
        cols += [h<<L for h in cols]
        for m in range(1,1<<(2*L)):
            if all((m & b).bit_count()%2 == 0 for b in B.values()):
                insert(rows,sum(((m & v).bit_count()%2)<<j for j,v in enumerate(cols)))
        increments.append((p,len(rows)-old))

    # Odd primes outside S cannot occur to odd valuation in a global
    # Kummer component: the roots are distinct modulo each such prime.
    bound = 2*n-len(rows)-2
    assert bound >= 0
    tors = 0
    for p in primerange(3,103):
        if p in S:
            continue
        def chi(x):
            z = pow(x%p,(p-1)//2,p)
            return -1 if z == p-1 else z
        order = 1+p+sum(chi((x-e[0])*(x-e[1])*(x-e[2])) for x in range(p))
        tors = gcd(tors,order)
    return bound,tors,S,increments,skipped

for I in patterns:
    c = I[-1]
    d = [c-2*i for i in I[:3]]
    g = gcd(*d)
    d = [h//g for h in d]
    A = [h*h for h in d]
    P = A[0]*A[1]*A[2]
    # z=(2t+c)/g. For Y²=prod(z²-A_i), E1 has X=z².
    # E2 has X=-P/z² and ordinate P*Y/z³. The two quotient
    # differentials are independent, so the Jacobian is isogenous to E1 x E2.
    e1 = sorted(A)
    e2 = sorted(-P//h for h in A)
    a,b = jac_factor(e1),jac_factor(e2)
    print(I, "rank bounds",(a[0],b[0]),"torsion divisors",(a[1],b[1]),
          "skipped",(a[4],b[4]))
    if a[0]+b[0] < 2:
        print("  low-rank certificate: roots, bad primes, independent local rows",
              (e1,a[2],a[3]),(e2,b[2],b[3]))
```
