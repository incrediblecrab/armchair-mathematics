```python
from itertools import product
from math import prod
from collections import defaultdict, Counter
from sympy import primerange

cases = [(0,11,14,17,32,47), (11,14,17,32,47,52), (0,1,4,14,17,32)]
small = list(primerange(2,53))

def xor(xs):
    a = 0
    for b in xs:
        a ^= b
    return a

def squareclass(n):
    assert n
    ans = int(n < 0)
    n = abs(n)
    for j,p in enumerate(small,1):
        while n%p == 0:
            n //= p
            ans ^= 1<<j
    assert n == 1
    return ans

def kummer(e,z):
    if z is None:
        return (1,)*5
    return tuple(z-a if z!=a else prod(a-b for b in e if b!=a) for a in e)

def solve(M,p):
    m = p*p
    for j in range(len(M)):
        t = next((i for i in range(j,len(M)) if M[i][j]%p),None)
        if t is None:
            return None
        M[j],M[t] = M[t],M[j]
        inv = pow(M[j][j],-1,m)
        M[j][j:] = [(a*inv)%m for a in M[j][j:]]
        for i in range(len(M)):
            if i!=j and (v:=M[i][j]):
                M[i][j:] = [(x-v*y)%m for x,y in zip(M[i][j:],M[j][j:])]
    return [r[-1] for r in M]

def tangent(S,p,cap):
    m = p*p
    F = [1]
    for s in S:
        F = [(a+s*b)%m for a,b in zip(F+[0],[0]+F)]
    U = [1]
    for k in range(1,2*cap+3):
        U.append(((F[k] if k<len(F) else 0)-sum(U[i]*U[k-i] for i in range(1,k)))*pow(2,-1,m)%m)
    for n in range(3,cap+1):
        d = n-3
        b = solve([[U[k+j+3] for j in range(d)]+[-U[k+n]%m]
                   for k in range(1,n-2)],p)
        if b is None:
            continue
        b.append(1)
        c0,c1,h0,h1 = [sum(a*U[k+j+3] for j,a in enumerate(b))%m for k in range(n-2,n+2)]
        if c0%p or c1%p:
            continue
        assert h0%p
        B = c0//p*pow(h0,-1,p)%p
        A = (c1//p-B*h1)*pow(h0,-1,p)%p
        v = (A-sum(S)*pow(2,-1,p)*B)%p
        if B or v:
            return (v*pow(B,-1,p)%p if B else p), (n,c0,c1,h0,h1,A,B)
        return None
    return None

for S in cases:
    D = prod(s-S[0] for s in S[1:])
    e = tuple(-D//(s-S[0]) for s in S[1:])
    # Base point W_0: z=infinity.  Four finite Weierstrass divisors
    # and [P_+ - W_0] generate 32 classes if independent. Rank <= 1
    # from turn 1 then proves this list exhausts J(Q)/2J(Q).
    generators = [kummer(e,z) for z in (*e[:4],0)]
    keys = [tuple(squareclass(a) for a in v) for v in generators]
    global_classes = [tuple(xor(keys[j][i] for j in range(5) if t>>j&1)
                            for i in range(5)) for t in range(32)]
    print("S",S,"distinct global classes",len(set(global_classes)),flush=True)
    if len(set(global_classes)) != 32:
        continue
    remain = set(range(32))
    cert = defaultdict(list)
    tangents = {}
    for p in primerange(7,152):
        if len(set(s%p for s in S))!=6:
            continue
        squares = {i*i%p for i in range(p)}
        def loc(v):
            assert all(a%p for a in v)
            return sum((a%p not in squares)<<i for i,a in enumerate(v))
        G = [loc(v) for v in generators]
        locids = [xor(G[j] for j in range(5) if t>>j&1) for t in range(32)]
        # In each local class, distinguish known disks (all six branch
        # and both infinity disks) from disks with no known point.
        known = defaultdict(set)
        other = defaultdict(set)
        known[loc(kummer(e,0))].add(p)
        for x in range(p):
            F = prod(x+s for s in S)%p
            if F not in squares:
                continue
            if F==0:
                i = next(i for i,s in enumerate(S) if (x+s)%p==0)
                c = loc(kummer(e,e[i-1] if i else None))
                known[c].add(x)
            else:
                z = D*pow((x+S[0])%p,-1,p)%p
                c = loc(tuple(z-a for a in e))
                other[c].add(x)
        tryt = []
        for t in sorted(remain):
            c = locids[t]
            if not other[c]:
                if not known[c]:
                    cert[p,"empty"].append(t)
                else:
                    tryt.append(t)
        remain.difference_update(cert.get((p,"empty"),[]))
        if tryt:
            T = tangent(S,p,48 if p<50 else 30)
            if T is not None:
                root,data = T
                for t in tryt:
                    if root not in known[locids[t]]:
                        cert[p,"clean known disks"].append(t)
                        remain.remove(t)
                if (p,"clean known disks") in cert:
                    tangents[p] = (root,data)
        if not remain:
            break
    print("certified mask partition",dict(cert))
    print("used tangents p:(zero_x=p means infinity,(n,c0,c1,h0,h1,A,B))",tangents)
    print("unresolved masks",sorted(remain))
    if not remain:
        maxima = []
        for s in S:
            blocks = defaultdict(list)
            for i in range(s+1,57):
                d = prod(p for p,k in __import__('sympy').factorint(i-s).items() if k%2)
                blocks[d].append(i)
            maxima.append((int(-s),max(map(len,blocks.values()),default=0)))
        print("complete finite x and largest positive squarefree group",maxima)
```
