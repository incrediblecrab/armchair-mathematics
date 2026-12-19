```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, prod

# Positive certificates use factors (i,) = X_i and (i,j) = X_i X_j - 1.
# With X_i=1+2w_i, w^e encodes the conditional function prod binom(x_i,e_i).
def pair(i,j):
    return tuple(sorted((i,j)))
def merge(*terms):
    return tuple(sorted(f for term in terms for f in term))
one = {():1}

@cache
def jets(term):
    # Coefficients of h^alpha in term(X+h); alpha is a multiset of indices.
    out = {((),()):1}
    for f in term:
        if len(f)==1:
            opts = (((),(f,)), (f,()))
        else:
            i,j = f
            opts = (((),(f,)), ((i,),((j,),)), ((j,),((i,),)), (f,()))
        nxt = Counter()
        for (a,m),v in out.items():
            for b,n in opts:
                nxt[tuple(sorted(a+b)),merge(m,n)] += v
        out = nxt
    return out

def alljets(F):
    H = defaultdict(Counter)
    for m,c in F.items():
        for (a,n),v in jets(m).items():
            H[a][n] += c*v
    return H

def diamond(F,G):
    A,B = alljets(F),alljets(G)
    H = Counter()
    for a in A.keys() & B.keys():
        y = tuple((i,i) for i in a)
        for m,c in A[a].items():
            for n,d in B[a].items():
                H[merge(m,n,y)] += c*d
    return H

# Divided difference of one factor on nodes T, with 5 the active variable.
def dd_factor(f,T):
    p = len(T)-1
    n = f.count(5)
    if p>n:
        return ()
    if p==0:
        return ((tuple(sorted(T[0] if i==5 else i for i in f)),),)
    if p==2 or len(f)==1:
        return ((),)
    if n==1:
        return (((next(i for i in f if i!=5),),),)
    return (((T[0],),), ((T[1],),))

def transfer(F,S):
    T = tuple(j for j in range(5) if j not in S)
    b = len(T)-1
    H = Counter()
    for m,c in F.items():
        factors = ((5,5),)*b + tuple(
            tuple(sorted(j if j in S else 5 for j in f)) for f in m)
        A = {(0,()):c}
        for f in factors:
            B = Counter()
            for (p,n),d in A.items():
                for q in range(p,min(b,p+f.count(5))+1):
                    for z in dd_factor(f,T[p:q+1]):
                        B[q,merge(n,z)] += d
            A = B
        for (p,n),d in A.items():
            if p==b:
                H[n] += d
    return H  # omits the common factor 2^(-b)

def branch(p):
    F = one
    for m in p:
        F = diamond(F,transfer(one,{i for i in range(4) if m&(1<<i)}))
    return transfer(F,{0,1})

@cache
def to_w(m):
    A = {():1}
    for f in m:
        if len(f)==1:
            opts = (((),1),(f,2))
        else:
            i,j = f
            opts = (((i,),2),((j,),2),(f,4))
        B = Counter()
        for a,v in A.items():
            for b,c in opts:
                B[tuple(sorted(a+b))] += v*c
        A = B
    return A

def compositions(k,n):
    if n==1:
        yield (k,)
    else:
        for i in range(k+1):
            for r in compositions(k-i,n-1):
                yield (i,)+r

# Check all four messages of the asymmetric graph before multiplying at the root.
for p in ((5,10,7),(13,14),(6,11),(9,), (5,5,10,7)):
    w = 2+sum(4-m.bit_count() for m in p)
    H = branch(p)
    A = Counter()
    mass = [0]*(w//2+1)
    for m,c in H.items():
        assert c>0 and sum(map(len,m))==w
        mass[sum(len(f)==2 for f in m)] += c
        for e,v in to_w(m).items():
            A[e] += c*v
    assert min(mass)>0
    if w%2:
        assert any((4,) in m and sum(len(f)==2 for f in m)==w//2 for m in H)
    assert all(v%2**w==0 for v in A.values())
    A = [(tuple(e.count(j) for j in range(5)),v//2**w) for e,v in A.items()]
    checks = 0
    for k in range(7):
        for x in compositions(k,5):
            a,b = x[:2]
            lhs = sum(v*prod(comb(i,j) for i,j in zip(x,e)) for e,v in A)
            rhs = 0
            for u,v,h in compositions(k-a-b,3):
                y = (a,b,u,v)
                rhs += prod(comb(k-sum(t for i,t in enumerate(y) if m&(1<<i))
                                 +4-m.bit_count(),4-m.bit_count()) for m in p)
            assert lhs==rhs,(p,x,lhs,rhs)
            checks += 1
    print("profile, weight, cone support, mass by number of Y factors, checked:",
          p,w,len(H),mass,checks,flush=True)

# Exact coefficient test of the product identity underlying the cone proof.
for a,b in product(range(19),repeat=2):
    for j in range(min(a,b)+1):
        assert sum(comb(a,l)*comb(b,l)*comb(l,j)
                   for l in range(j,min(a,b)+1)) == comb(a+b-j,a)*comb(a,j)
print("Normalized Hadamard product coefficient identities verified for 0<=a,b<=18.")
```
