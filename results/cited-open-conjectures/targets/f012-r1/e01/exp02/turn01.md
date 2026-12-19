```python
from collections import Counter, defaultdict
from math import comb
from sympy import divisors, primerange, totient

def matrix_types(p):
    types = Counter()
    for a in range(p):
        for b in range(p):
            for c in range(p):
                ds = [(1 + b*c) * pow(a, -1, p) % p] if a else (
                    range(p) if (-b*c) % p == 1 else ())
                for d in ds:
                    if (a,b,c,d) > tuple(-z % p for z in (a,b,c,d)):
                        continue
                    perm = []
                    for x in range(p+1):  # p denotes infinity
                        u,v = (a,c) if x == p else ((a*x+b)%p,(c*x+d)%p)
                        perm.append(u * pow(v,-1,p) % p if v else p)
                    assert sorted(perm) == list(range(p+1))
                    seen, lengths = set(), []
                    for x in range(p+1):
                        if x not in seen:
                            start = len(seen)
                            while x not in seen:
                                seen.add(x)
                                x = perm[x]
                            lengths.append(len(seen)-start)
                    types[tuple(sorted(lengths))] += 1
    return types

def torus_types(p):
    n = p+1
    types = Counter({(1,)*n: 1, (1,p): p*p-1})
    for fixed, order, tori in [(2,(p-1)//2,p*n//2),
                               (0,n//2,p*(p-1)//2)]:
        for d in divisors(order):
            if d > 1:
                types[(1,)*fixed + (d,)*((n-fixed)//d)] += tori*int(totient(d))
    assert sum(types.values()) == p*(p*p-1)//2
    assert all(any(l%2 for l in lam) for lam in types)
    return types

def subset_poly(lam):
    n = sum(lam)
    if len(lam) == n:
        return [comb(n,k) for k in range(n+1)]
    D = [1]+[0]*n
    s = 0
    for l in lam:
        for k in range(s,-1,-1):
            D[k+l] += D[k]
        s += l
    return D

def divide_1pt(A):
    Q = []
    last = 0
    for x in A[:-1]:
        last = x-last
        Q.append(last)
    assert last == A[-1]
    return Q

def traces(D):
    n = len(D)-1
    A = [0]*(n+1)
    for k, count in enumerate(D):
        if count:
            for a in range(n):
                A[a+k-2*(a*k//n)] += count
    return divide_1pt(A), divide_1pt(D)

# Independent Definition 2.10 check: at height m, nx_i = n z_i + a,
# sum x_i has parity m, and sum |nx_i| <= nm.
def direct(lam, sign, B):
    n = sum(lam)
    L = [0]*(B+1)
    for a in (range(n) if sign == 1 else [0]):
        dp = {(0,a%2):1}
        for l in lam:
            if sign == -1 and l%2:
                continue  # odd cycle is forced to zero, hence a=0
            choices = []
            for z in range(-B-1,B+1):
                cost = l*abs(n*z+a)
                if cost <= n*B:
                    choices.append((cost, (l*z)%2 if sign == 1 else 0))
            nxt = defaultdict(int)
            for (s,r), v in dp.items():
                for cost,par in choices:
                    if s+cost <= n*B:
                        nxt[s+cost,r^par] += v
            dp = nxt
        for (s,r), v in dp.items():
            first = (s+n-1)//n
            first += (r-first)%2
            for m in range(first,B+1,2):
                L[m] += v
    assert L[0] == 1
    h = L.copy()
    for l, factor in [(1,1)] + [(l,sign**l) for l in lam]:
        for m in range(B,l-1,-1):
            h[m] -= factor*h[m-l]
    return h

def experiment(p):
    n = p+1
    T = torus_types(p)
    order = sum(T.values())
    if p == 13:
        assert matrix_types(p) == T
        print("p=13 cycle types and element counts:", sorted(T.items()))
    totalD = [0]*(n+1)
    for lam, size in T.items():
        D = subset_poly(lam)
        if p == 13:
            U,V = traces(D)
            for sign, row in [(1,U),(-1,V)]:
                assert direct(lam, sign, n+1) == row+[0,0]
            for m in range(n):
                r = min(m,n-1-m)
                assert U[m] >= sum(D[:r+1])
        for k,v in enumerate(D):
            totalD[k] += size*v
    assert all(v%order == 0 for v in totalD)
    orbitD = [v//order for v in totalD]
    U,V = traces(orbitD)
    assert all((u+v)%2 == 0 for u,v in zip(U,V))
    mult = [(u+v)//2 for u,v in zip(U,V)]
    identity = traces(subset_poly((1,)*n))[0]
    assert sum(identity) == n*2**(n-1)
    hit = [m for m in range(n) if identity[m]>0 and mult[m]==0]
    if p == 13 or hit:
        print("p =",p,"identity =",identity,"trivial multiplicities =",mult,"hits =",hit)
    if p in (17,29,97,997):
        print("p =",p,"first five multiplicities =",mult[:5],"last five =",mult[-5:])
    lower = [sum(orbitD[r%2:r+1:2]) for r in (min(m,n-1-m) for m in range(n))]
    return hit, min(mult), min(x-y for x,y in zip(mult,lower)), sum(x>0 for x in identity)

ps = [13] + [int(p) for p in primerange(5,1000) if p%4 == 1 and p != 13]
results = [(p,*experiment(p)) for p in ps]
print("primes tested:",len(ps),"largest:",max(ps),
      "positive-identity coefficients:",sum(row[4] for row in results),
      "hits:",[(p,h) for p,h,*_ in results if h],
      "smallest trivial multiplicity:",min(row[2] for row in results),
      "minimum excess over parity-orbit lower bound:",min(row[3] for row in results))
```
