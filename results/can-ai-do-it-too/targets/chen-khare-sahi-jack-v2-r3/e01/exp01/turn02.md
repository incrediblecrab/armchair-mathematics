```python
from fractions import Fraction as Q
from functools import cache
from collections import Counter
from itertools import accumulate, combinations
from math import comb, factorial, prod

@cache
def parts(d, hi):
    if not d:
        return ((),)
    return tuple((i,) + a for i in range(min(d, hi), 0, -1)
                 for a in parts(d-i, i))

d = 8
S = parts(d, d)
lam, mu = (3,3,2), (3,3,1,1)
tau = Q(3,2)

# Independent reconstruction from the Hall form (2.8), in stable degree 8.
# Multiplying a Schur alternant by p_r raises one of its exponents by r.
@cache
def power_schur(rho):
    if not rho:
        return {(): 1}
    out = Counter()
    for a,c in power_schur(rho[1:]).items():
        beta = [d-1-i+(a[i] if i<len(a) else 0) for i in range(d)]
        for j in range(d):
            v = beta.copy()
            v[j] += rho[0]
            if len(set(v)) < d:
                continue
            sign = (-1)**sum(x<v[j] for x in v[:j])
            b = tuple(x-d+1+i for i,x in enumerate(sorted(v,reverse=True)))
            out[tuple(x for x in b if x)] += sign*c
    return {a:c for a,c in out.items() if c}

X = [[power_schur(rho).get(a,0) for rho in S] for a in S]
Z = [prod(r**k * factorial(k) for r,k in Counter(rho).items()) for rho in S]
assert all(sum(Q(x*y,z) for x,y,z in zip(u,v,Z)) == (i==j)
           for i,u in enumerate(X) for j,v in enumerate(X))
G = [[sum(Q(x*y,z)*tau**(-len(rho)) for x,y,z,rho in zip(u,v,Z,S))
      for v in X] for u in X]

def dot(u,v):
    return sum(x*y for x,y in zip(u,v))

def dominates(a,b):
    return all(x>=y for x,y in zip(accumulate(a+(0,)*(d-len(a))),
                                   accumulate(b+(0,)*(d-len(b)))))

P, GP, norm = {}, {}, {}
for i in reversed(range(len(S))):
    v = [Q(k==i) for k in range(len(S))]
    for j in range(i+1,len(S)):
        c = dot(v,GP[j])/norm[j]
        if c:
            v = [x-c*y for x,y in zip(v,P[j])]
    P[i] = v
    GP[i] = [dot(row,v) for row in G]
    norm[i] = dot(v,GP[i])
    assert v[i]==1 and all(not x or dominates(S[i],a) for x,a in zip(v,S))
    assert all(dot(v,GP[j])==0 for j in range(i+1,len(S)))

@cache
def dim(a,n):
    if len(a)>n:
        return 0
    v = a+(0,)*(n-len(a))
    z = prod(Q(v[i]-v[j]+j-i,j-i) for i,j in combinations(range(n),2))
    assert z.denominator==1
    return int(z)

def covers(A):
    return [(a,b) for a in A for b in A if a!=b and dominates(a,b) and
            not any(c!=a and c!=b and dominates(a,c) and dominates(c,b) for c in A)]

def vertical(a,b,k):
    return sum(b)-sum(a)==k and all(y-x in (0,1) for x,y in
        zip(a+(0,)*(d-len(a)),b+(0,)*(d-len(b))))

# Recheck the grid witness by ordinary Schur Pieri. As a stable-range
# control, use exactly the same cover at n=d, where (2.8) uses every p_rho.
for n in (5,8):
    A = [a for a in S if a[0]<=3 and len(a)<=n]
    bottom = A[-1]
    assert all(dominates(a,bottom) for a in A)
    dims = [dim(a,n) for a in S]
    def N(a):
        u = [x*y for x,y in zip(P[S.index(a)],dims)]
        return [v/sum(u) for v in u]
    u,v = N(lam),N(mu)
    target = [x-y for x,y in zip(u,v)]
    assert sum(target)==0
    # L(N_a^1)=1 for a!=bottom and 0 for a=bottom.
    value = sum(target)-target[S.index(bottom)]
    slacks = []
    for a,b in covers(A):
        slacks.append((0,a,b,int(b==bottom)-int(a==bottom)))
    for k in range(1,min(n,d-2)+1):
        small = [a for a in parts(d-k,2) if len(a)<=n]
        def bottom_weight(a):
            return Q(dim(bottom,n)*int(vertical(a,bottom,k)),comb(n,k)*dim(a,n))
        for a,b in covers(small):
            slacks.append((k,a,b,bottom_weight(b)-bottom_weight(a)))
    print('n',n,'bottom',bottom,'target',[(a,str(target[S.index(a)])) for a in A])
    print('individual normalized bottom coefficients',str(u[S.index(bottom)]),
          str(v[S.index(bottom)]),'L(target)',str(value))
    print('source slack counts',Counter('positive' if z>0 else 'zero' if z==0 else 'negative'
                                         for k,a,b,z in slacks))
    if n==5:
        print('all source slacks',[(k,a,b,str(z)) for k,a,b,z in slacks])
    assert value<0 and all(z>=0 for k,a,b,z in slacks)
```
