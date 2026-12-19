```python
from math import comb, factorial as fac
from fractions import Fraction as Q
from sympy import integer_nthroot

# A prefix of size m is stored by total y,z degree 2a, then by y exponent.
# Its omitted x exponent is e=m+1-2a. Compute one incoming group's contribution.
def group(row, m, r, a, k):
    e, b = m + 1 - 2*a, k-a
    out = [0]*(2*k+1)
    if b and r-2*b+e < 0:
        return out

    def add(l, j, h, n, shift, weight):
        # [w^n] y^shift (y+wz)^l (z+wy)^j / (1-w^2)^h;
        # any extra z factor is implicit from homogeneity.
        if not weight or n < 0:
            return
        for u in range(l+1):
            for v in range(j+1):
                rem = n-u-v
                if rem < 0 or rem % 2:
                    continue
                c = comb(rem//2+h-1, h-1) if h else int(rem == 0)
                out[l-u+v+shift] += weight*comb(l,u)*comb(j,v)*c

    for i, f in enumerate(row):
        if not f:
            continue
        j = 2*a-i
        if not b:
            add(i,j,2*a,r,0,f)
            continue
        # w=u+u^2 L(w), L=(y+wz)(z+wy)/(1-w^2)^2.
        # Shifted Lagrange inversion applied to (w/u)^e D(w):
        # binom(r-b+e-1,b-1)/b times
        #   e[w^(r-b)]D L^b + [w^(r-b-1)]D' L^b.
        add(i+b,j+b,2*k,r-b,0,e*f)
        add(i+b-1,j+b,2*k,r-b-1,0,i*f)
        add(i+b,j+b-1,2*k,r-b-1,1,j*f)
        add(i+b,j+b,2*k+1,r-b-2,0,4*a*f)
    if b:
        c = comb(r-b+e-1,b-1)
        assert all(c*x % b == 0 for x in out)
        out = [c*x//b for x in out]
    return out

def insert(rows,m,r,K):
    result = {}
    for k in range(min(K,(m+r+1)//2)+1):
        parts = [group(row,m,r,a,k) for a,row in rows.items() if a <= k]
        v = list(map(sum,zip(*parts))) if parts else []
        if any(v):
            result[k] = v
    return result

def triple(p,r,q,k):
    first = insert({0:[1]},0,p,k)
    prefix = insert(first,p,r,k)
    groups = {a:group(v,p+r,q,a,k) for a,v in prefix.items()}
    return groups, list(map(sum,zip(*groups.values())))

def gamma(v,s):
    assert all(not x for j,x in enumerate(v) if j%2 != s)
    row = v[s::2]
    assert len(row) == 5 and row == row[::-1]
    g0 = row[0]
    g1 = row[1]-4*g0
    return g0,g1,row[2]-6*g0-2*g1

# Independent check directly from the definitions, without forest series.
def direct(profile,k):
    trees = {((0,0),)}  # preorder (depth,label)
    for label,r in enumerate(profile,1):
        for _ in range(r):
            new = set()
            for T in trees:
                for j,(d,_) in enumerate(T):
                    end = j+1
                    while end<len(T) and T[end][0]>d:
                        end += 1
                    new.add(T[:end]+((d+1,label),)+T[end:])
            trees = new
    v = [0]*(2*k+1)
    for T in trees:
        deg, stack = [0]*len(T), []
        for j,(d,_) in enumerate(T):
            del stack[d:]
            if d:
                deg[stack[-1]] += 1
            stack.append(j)
        oe = sum(d%2 for (d,_),z in zip(T,deg) if z%2 == 0)
        odd = sum(z%2 for z in deg)
        if oe+odd == 2*k:
            v[oe] += 1
    return v

def C(a,L):
    return sum(Q(2*h,fac(h)*fac(2*h-1)*fac(a-h)*fac(2*a))
               * L**(3*a-h-1) for h in range(1,a+1))

def D(k,L,M):
    return sum(Q(2*a,fac(k-a)*fac(2*k))*C(a,L)*M**(3*k-a-1)
               for a in range(1,k+1))

grid = 10**100
def root_bounds(x,d):
    n = int(integer_nthroot(x.numerator*grid**d//x.denominator,d)[0])
    return Q(n,grid), Q(n+1,grid)

def parity_floor(bounds,mult,s):
    vals = [2*((x*mult-s)//2)+s for x in bounds]
    assert vals[0] == vals[1] and vals[0]>0
    return vals[0]

unit = 10**9
for s in (0,1):
    k = 4+s
    small = (2,2,4+s)
    _, v = triple(*small,k)
    assert v == direct(small,k)
    print("direct check:",small,"gamma:",gamma(v,s))

    L = root_bounds(Q(1,fac(2*k-1)),k-1)
    # C(1,L)=L, and C(k,L)/L is increasing with positive coefficients.
    M = (root_bounds(fac(k)*C(k,L[0])/L[0],k-1)[0],
         root_bounds(fac(k)*C(k,L[1])/L[1],k-1)[1])
    Dlo,Dhi = D(k,L[0],M[0]),D(k,L[1],M[1])
    expected = tuple(Q(2*comb(k,s+2*j)*2**(s+2*j),4**k) for j in range(3))
    print("s =",s,"predicted g/sum(row) =",expected,
          "limiting ratio =",4*expected[0]*expected[2]/expected[1]**2)
    print("p | floor(1e9*quartic ratio) | floor bounds for 1e9*actual/predicted total"
          " | floor(1e9*last/first group mass)")
    for p in (8,16,32,64,256,1024,2**16,2**24):
        r = parity_floor(L,p**3,0)
        q = parity_floor(M,p**9,s)
        groups,v = triple(p,r,q,k)
        g0,g1,g2 = gamma(v,s)
        ratio = Q(4*g0*g2,g1*g1)
        total = sum(v)
        normal = Q(total,p**(27*k-14))
        print(p, int(unit*ratio), (unit*normal//Dhi,unit*normal//Dlo),
              unit*sum(groups[k])//sum(groups[1]))
        if p == 8 or ratio >= 1:
            print("  profile, i, exact gamma, discriminant sign:",
                  (p,r,q),(p+r+q)//2-4,(g0,g1,g2),
                  (g1*g1>4*g0*g2)-(g1*g1<4*g0*g2))
        if p == 2**24:
            print("  max |group gamma/group mass - predicted|, upper bound in 1e-12 units:",
                  max(-((-10**12*abs(Q(x,sum(vv))-y))//1)
                      for vv in groups.values() for x,y in zip(gamma(vv,s),expected)))
```
