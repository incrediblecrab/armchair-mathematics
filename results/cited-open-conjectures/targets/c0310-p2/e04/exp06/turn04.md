```python
from math import comb, factorial, gcd, prod
from functools import cache
from itertools import combinations, product
from time import monotonic

@cache
def G(n, z):
    mid = (n+1)//2 if n % 2 else 1
    return mid*prod(h*(n+1-h)+(n+1-2*h)**2*z for h in range(1,n//2+1))

@cache
def f(n, t):
    return prod(n+1-h+h*t for h in range(1,n+1))

def minor(J, entry, x):
    a,b,c = (entry(j,x) for j in J)
    d,e,fv = (entry(j+1,x) for j in J)
    g,h,i = (entry(j+2,x) for j in J)
    return a*(e*i-fv*h)-b*(d*i-fv*g)+c*(d*h-e*g), a*e*i

def coefficients(values):
    newton, fact = [], 1
    while values:
        q, rem = divmod(values[0],fact)
        assert not rem
        newton.append(q)
        fact *= len(newton)
        values = [b-a for a,b in zip(values,values[1:])]
    p = [newton[-1]]
    for i in range(len(newton)-2,-1,-1):
        p = [newton[i]-i*p[0]]+[a-i*b for a,b in zip(p,p[1:])]+[p[-1]]
    return p

@cache
def weights(D):
    return tuple(comb(D-2*h,D//2-h) for h in range(D//2+1))

def examine(J):
    D = sum(J)+3
    d = D//2
    E = prod(factorial(j) for j in J)*prod(b-a for a,b in combinations(J,2))
    L0 = prod(factorial(i+j) for i,j in enumerate(J))
    assert minor(J,f,0) == (E,L0)
    vals = [minor(J,G,z) for z in range(d+1)]
    # G is the gamma polynomial of one entry, obtained by pairing reversed factors.
    gamma = coefficients([L0*F-E*L for F,L in vals])
    F1,L1 = minor(J,f,1)
    assert sum(x << (D-2*h) for h,x in enumerate(gamma)) == L0*F1-E*L1
    w = [g*b for g,b in zip(gamma,weights(D))]
    B = A = nb = nz = 0
    worst = None
    for j,x in enumerate(w):
        B += x
        A += abs(x)
        if j == 0:
            assert B == 0
        else:
            nb += B < 0
            nz += B == 0
            if A and (worst is None or B*worst[1]<A*worst[0]):
                worst = B,A,j
    if nb or nz or J == (1,3,5):
        original = [minor(J,f,t) for t in range(D+1)]
        F = coefficients([p for p,l in original])
        L = coefficients([l for p,l in original])
        H = [L0*p-E*l for p,l in zip(F,L)]
        assert F == F[::-1] and H == H[::-1]
        assert all(H[k] == sum(gamma[h]*comb(D-2*h,k-h) for h in range(k+1))
                   for k in range(d+1))
        if nb or nz:
            print("PREFIX EXCEPTION",J,"negative",nb,"zero interior",nz,
                  "first negative H",next(((k,x) for k,x in enumerate(H) if x<0),None),
                  "first negative F",next(((k,x) for k,x in enumerate(F) if x<0),None),
                  flush=True)
        if J == (1,3,5):
            scale = gcd(*w)
            print("Reconstruction example:",dict(J=J,D=D,E=E,L0=L0,
                  common_weight_factor=scale,weighted_terms=[x//scale for x in w],
                  F=F[:d+1]),flush=True)
    return D,nb,nz,min(gamma)<0,worst

def batch(name, cases):
    start = monotonic()
    count = prefixes = positions = negatives = interior_zero = with_ng = 0
    worst = None
    for J in cases:
        D,nb,nz,ng,(b,a,j) = examine(J)
        count += 1
        prefixes += D//2+1
        positions += D+1
        negatives += nb
        interior_zero += nz
        with_ng += ng
        if worst is None or b*worst[1]<a*worst[0]:
            worst = b,a,J,j
    b,a,J,j = worst
    common = gcd(b,a)
    print(name,dict(cases=count,prefixes=prefixes,monomials=positions,
          negative_prefixes=negatives,zero_nonedge_prefixes=interior_zero,
          with_negative_gamma=with_ng,worst_J=J,worst_j=j,
          floor_1e12_B_over_abs=10**12*b//a,
          exact_worst_ratio=(b//common,a//common) if (a//common).bit_length()<700 else None,
          seconds=round(monotonic()-start,2)),flush=True)

batch("All three singleton blocks through column 48",
      (J for J in combinations(range(49),3) if J[1]-J[0]>=2 and J[2]-J[1]>=2))
batch("Widely separated blocks or large common shift, beyond column 48",
      ((s,s+1+u,s+2+u+v) for s,u,v in
       product((0,1,6,24,64),(1,2,4,8,16,32,64),(1,2,4,8,16,32,64))
       if s+2+u+v>48))
```
