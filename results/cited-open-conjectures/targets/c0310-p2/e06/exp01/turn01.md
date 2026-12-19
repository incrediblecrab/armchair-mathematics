```python
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb, prod
from fractions import Fraction

# Integer coefficient vectors in Z[t]/(t^4), in ascending degree.
one, zero = (1, 0, 0, 0), (0, 0, 0, 0)

def mul(x, y):
    a,b,c,d = x
    e,f,g,h = y
    return (a*e, a*f+b*e, a*g+b*f+c*e, a*h+b*g+c*f+d*e)

def add(x, y):
    return tuple(a+b for a,b in zip(x,y))

def neg(x):
    return tuple(-a for a in x)

@cache
def T(n,d):
    # T_t(n,n+d); subtract successive upper limits of the stated recurrence.
    if n == 1:
        return one
    m = n-1+d
    return add(T(n,d-1) if d else zero, mul((m,-d,0,0), T(n-1,d)))

@cache
def elementary(n,k):
    if k < n:
        return 0
    if n == 1:
        return 1
    return elementary(n,k-1) + (k-1)*elementary(n-1,k-1)

def bareiss(a):
    a = [row[:] for row in a]
    prev = sign = 1
    for i in range(len(a)-1):
        p = next((p for p in range(i,len(a)) if a[p][i]), None)
        if p is None:
            return 0
        if p != i:
            a[i],a[p] = a[p],a[i]
            sign = -sign
        pivot = a[i][i]
        for j in range(i+1,len(a)):
            for k in range(i+1,len(a)):
                a[j][k] = (pivot*a[j][k]-a[j][i]*a[i][k])//prev
        prev = pivot
    return sign*a[-1][-1]

@cache
def shifts(r,L):
    out = []
    for u in combinations_with_replacement(range(r),L):
        d = [0]*r
        for i in u:
            d[i] += 1
        out.append(tuple(d))
    return out

@cache
def entry(n):
    v = one
    for h in range(1,n+1):
        v = mul(v,(n+1-h,h,0,0))
    return v

def original(J):
    # Signed Laplace expansion over column subsets, directly from (8.1).
    @cache
    def det(mask):
        i = mask.bit_count()-1
        if i < 0:
            return one
        v, sub = zero, mask
        while sub:
            bit = sub & -sub
            j = bit.bit_length()-1
            q = mul(entry(i+J[j]),det(mask^bit))
            v = add(v,neg(q) if (mask>>(j+1)).bit_count()%2 else q)
            sub ^= bit
        return v
    return det((1<<len(J))-1)

def expansion(J):
    N = tuple(j+1 for j in J)
    r,S = len(J),sum(N)
    pref = tuple((-1)**k*comb(S,k) if k <= S else 0 for k in range(4))
    total = [0]*4
    cubics, collision = [], []
    for L in range(4):
        groups = {}
        part = [0]*4
        coll = 0
        for d in shifts(r,L):
            K = tuple(n+s for n,s in zip(N,d))
            repeated = len(set(K)) < r
            if L == 3 and repeated:
                continue
            v = pref
            for n,s in zip(N,d):
                v = mul(v,T(n,s))
            for i,j in combinations(range(r),2):
                v = mul(v,(K[j]-K[i], d[i]-d[j],0,0))
            if L == 3:
                key = tuple(sorted(K))
                groups[key] = groups.get(key,0)+v[0]
            else:
                for k in range(L,4):
                    part[k] += v[k-L]
                if repeated:
                    coll += v[3-L]
        if L == 3:
            for K,raw in groups.items():
                delta = prod(b-a for a,b in combinations(K,2))
                path = bareiss([[elementary(n,k) for k in K] for n in N])
                assert path >= 0 and raw == delta*path, (J,K,raw,path)
                part[3] += delta*path
        for k in range(4):
            total[k] += part[k]
        cubics.append(part[3])
        collision.append(coll)
    return tuple(total),tuple(cubics),tuple(collision)

cases = [J for r in range(1,6) for J in combinations(range(10),r)]
cases += [(0,1,2,31),(0,1,31,32),(8,9,64,72),(32,33,34,35),
          (0,1,2,3,4,5),(0,1,3,4,7,8),(2,5,8,11,14,17)]
minimum = {}
negative = []
counts = [0]*4

for J in cases:
    v,B,C = expansion(J)
    direct = original(J)
    assert v == direct, (J,v,direct)
    D = sum(J)+comb(len(J),2)
    if v[3] < 0:
        negative.append((J,D,v,B,C))
    if D >= 6:
        counts[0] += 1
        counts[1] += B[2]+B[3] < 0
        counts[2] += sum(min(0,b) for b in B[:3])+B[3] < 0
        counts[3] += any(C)
        for key,x in [('net_cubic/size3',Fraction(v[3],B[3])),
                      ('(size3+L2)/size3',Fraction(B[3]+B[2],B[3])),
                      ('after_all_negative_layers/size3',
                       Fraction(B[3]+sum(min(0,b) for b in B[:3]),B[3]))]:
            item = (x,J,B,C)
            if key not in minimum or item < minimum[key]:
                minimum[key] = item
    if J in ((3,4),(0,1,2),(0,1,2,3,4,5),(8,9,64,72)):
        print("example J, coefficients 0..3, cubic by L=0..3, repeated-K part by L:",
              J,v,B,C)

print("independent product checks:",len(cases),"negative full cubics:",negative[:3])
print("D>=6 count, size3 fails to cover L2 alone, size3 fails to cover all negative layers alone, nonzero collision correction:",counts)
for key,val in minimum.items():
    print("minimum",key,":",val)
```
