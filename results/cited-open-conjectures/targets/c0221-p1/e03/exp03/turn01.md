```python
from itertools import combinations
from functools import cache
from math import gcd, prod
from collections import Counter

def weights(d, n=7, lo=0):
    if n == 1:
        if d >= lo:
            yield (d,)
        return
    for a in range(lo, d // n + 1):
        for tail in weights(d-a, n-1, a):
            yield (a,) + tail

@cache
def basis(d):
    # For weight w, alternate the distinct first-five orbit sum with
    # last exponents b,c. Edges not incident to min(w) form a basis.
    return tuple((w,b,c) for w in weights(d)
                 for b,c in combinations(sorted(set(w))[1:], 2))

def pencil(orders):
    target = basis(11)
    blocks = [basis(11-k) for k in orders]
    index = {(k,label): i for i,(k,label) in enumerate(
        (k,label) for k,block in zip(orders, blocks) for label in block)}
    A = [[0]*len(index) for _ in target]
    B = [[0]*len(index) for _ in target]
    for i,(w,b,c) in enumerate(target):
        rest = list(w)
        for t in (w[0], b, c):
            rest.remove(t)
        # Coefficient at this monomial is the target basis coordinate:
        # only edge (b,c) contributes to the triangle (min(w),b,c).
        beta = [w[0], *rest, b, c]
        for k in orders:
            for j in range(7):
                if beta[j] < k:
                    continue
                a = beta.copy()
                a[j] -= k
                u,v,z = a[0],a[5],a[6]
                if len({u,v,z}) != 3:
                    continue
                wt = tuple(sorted(a))
                # Alternation coefficient = oriented triangle boundary.
                for s,t,sign in ((v,z,1),(u,z,-1),(u,v,1)):
                    if s > t:
                        s,t,sign = t,s,-sign
                    if s == wt[0]:
                        continue
                    col = index[k,(wt,s,t)]
                    A[i][col] += sign
                    B[i][col] += sign*a[j]
    return A,B

def exact_rank(M):
    M = [r.copy() for r in M]
    h,n = len(M),len(M[0])
    i = 0
    for j in range(n):
        p = min((s for s in range(i,h) if M[s][j]),
                key=lambda s: abs(M[s][j]), default=None)
        if p is None:
            continue
        M[i],M[p] = M[p],M[i]
        v = M[i][j]
        tail = M[i][j+1:]
        for s in range(i+1,h):
            u = M[s][j]
            if not u:
                continue
            g = gcd(u,v)
            f,e = v//g,u//g
            t = [f*x-e*y for x,y in zip(M[s][j+1:],tail)]
            g = gcd(*t)
            if g > 1:
                t = [x//g for x in t]
            M[s][j:] = [0]+t
        i += 1
        if i == h:
            break
    return i

def modular_witness(M,p):
    N = [[x%p for x in r] for r in M]
    h,n = len(N),len(N[0])
    ids,cols,pivs = list(range(h)),[],[]
    for j in range(n):
        i = len(cols)
        s = next((s for s in range(i,h) if N[s][j]),None)
        if s is None:
            continue
        ids[i],ids[s] = ids[s],ids[i]
        N[i],N[s] = N[s],N[i]
        v = N[i][j]
        cols.append(j)
        pivs.append(v)
        inv = pow(v,-1,p)
        for s in range(i+1,h):
            f = N[s][j]*inv % p
            if f:
                N[s][j:] = [(x-f*y)%p for x,y in zip(N[s][j:],N[i][j:])]
        if len(cols) == h:
            break
    rows = ids[:len(cols)]
    parity = sum(x>y for x,y in combinations(rows,2)) % 2
    det = (-1)**parity * prod(pivs) % p
    print("minor: prime, rank, omitted rows, omitted cols (0-based), det:",
          p,len(cols),sorted(set(range(h))-set(rows)),
          sorted(set(range(n))-set(cols)),det,flush=True)
    return len(cols)

A,B = pencil((1,2))
def at(q):
    return [[x+q*y for x,y in zip(r,s)] for r,s in zip(A,B)]

print("R_d, d=3..11:", [len(basis(d)) for d in range(3,12)],flush=True)
r0 = exact_rank(A)
rc = exact_rank(pencil(tuple(range(1,8)))[0])
print("shape, two-generator rank at zero, full classical rank:",
      (len(A),len(A[0])),r0,rc,flush=True)
assert (len(A),len(A[0]),r0,rc) == (99,110,83,98)

print("q=1",flush=True)
rmod = modular_witness(at(1),1009)
if rmod == 99:
    print("Formal rank 99: counterexample.")
else:
    ranks = Counter()
    for q in range(1,85):
        M = at(q)
        r = exact_rank(M)
        ranks[r] += 1
        if r == 99:
            from sympy import nextprime
            print("Full rational rank at q =",q,flush=True)
            p = 1009
            while modular_witness(M,p) != 99:
                p = int(nextprime(p))
            break
    else:
        print("Exact rational rank histogram at q=1..84:",dict(ranks))
        print("All 99-minors vanish: divisible by q^16, quotient degree <=83.")
        print("Formal rank lower bound from exact evaluations:",max(ranks))
```
