```python
from collections import Counter, defaultdict
from functools import cache
from math import comb, factorial, prod

def shapes(T=(), budget=5):
    yield T
    for a in range(1, budget+1):
        for b in range(1, budget+2-a):
            if not T or T[-1] <= (a,b):
                yield from shapes(T+((a,b),), budget-(a+b-1))

@cache
def rank(T):
    return sum(a+b-1 for a,b in T)

def partitions(n):
    if n == 0:
        yield ()
    else:
        for p in partitions(n-1):
            yield p+((n-1,),)
            for i in range(len(p)):
                yield p[:i]+(p[i]+(n-1,),)+p[i+1:]

@cache
def block_refinements(a,b):
    f = Counter()
    for p in partitions(a+b):
        shape = []
        for s in p:
            if len(s) == 1:
                continue
            l = sum(v<a for v in s)
            if l == 0 or l == len(s):
                break
            shape.append((l,len(s)-l))
        else:
            f[tuple(sorted(shape))] += 1
    return f

def refinements(T):
    f = Counter({():1})
    for ab in T:
        g = Counter()
        for P,c in f.items():
            for Q,e in block_refinements(*ab).items():
                g[tuple(sorted(P+Q))] += c*e
        f = g
    return f

# Z_st=(-x)^d, E_st=(-1)^d. By the definitions, K=Z^{-1}E
# and -bar(K)=(x*delta-K)/(x-1). Thus H*=Q^{-1} Z, where
# Q=(x*Z-E)/(x-1), i.e. Q_st=(-1)^d (1+x+...+x^d).
F = {():[1]}  # F = Q^{-1}, entries from the minimum
C = defaultdict(lambda: [0]*3)
for T in sorted(shapes(), key=rank):
    k = rank(T)
    if k:
        v = [0]*(k+1)
        subs = refinements(T)
        assert subs.pop(T) == 1
        for U,c in subs.items():
            d = k-rank(U)
            for i,f in enumerate(F[U]):
                for h in range(d+1):
                    v[i+h] -= (-1)**d*c*f
        F[T] = v

    # Eliminate F_{0,top} from H* = F Z using F Q = delta.
    # Each proper flat contributes (-1)^(d+1) F_{0,T} (1+...+x^(d-1)).
    d = 6-k
    h = [0]*6
    for i,f in enumerate(F[T]):
        for j in range(d):
            h[i+j] += (-1)**(d+1)*f
    assert h == h[::-1]
    a = h[0]
    b = h[1]-5*a
    c = h[2]-10*a-3*b
    A,B = sum(i for i,j in T),sum(j for i,j in T)
    den = prod(factorial(i)*factorial(j) for i,j in T)
    den *= prod(factorial(z) for z in Counter(T).values())
    lab,rem = divmod(factorial(A)*factorial(B),den)
    assert rem == 0
    for j,g in enumerate((a,b,c)):
        C[A,B][j] += lab*g

def gamma(m,n):
    return tuple(sum(comb(m,A)*comb(n,B)*g[j] for (A,B),g in C.items()) for j in range(3))

def discr(m,n):
    a,b,c = gamma(m,n)
    return b*b-4*a*c

def sep(m,n):
    a,b,c = gamma(m,n)
    return 4*b-16*a-c  # -16 Gamma(-1/4)

assert gamma(1,6) == (1,52,136)
assert gamma(2,6) == (187,5451,9922)
print("independent incidence computation; number of proper types:", len(F))
print("symmetric binomial coefficient table:", sorted((k,v) for k,v in C.items() if k[0]<=k[1]))
for p,q,fixed in ((2,6,True),(3,5,True),(4,4,False)):
    for name,fn,D in (("discriminant",discr,10),("separator",sep,5)):
        V = {(i,j):fn(p+i,q+j) for i in range(1 if fixed else D+1) for j in range(D+1)}
        W = {(i,j):sum((-1)**(i+j-k-l)*comb(i,k)*comb(j,l)*V[k,l]
                       for k in range(i+1) for l in range(j+1)) for i,j in V}
        print(name,(p,q),"Newton coefficients",len(W),"nonpositive",sum(z<=0 for z in W.values()),
              "min",min(W.values()),"constant",W[0,0])
        if name == "separator":
            print("separator rows:", [[W[i,j] for j in range(D+1)] for i in range(1 if fixed else D+1)])
```
