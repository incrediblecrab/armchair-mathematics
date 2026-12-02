```python
from itertools import product, combinations_with_replacement
from functools import reduce, lru_cache
from math import comb, prod

S = [tuple(i+1 for i in range(6) if m & (1<<i)) for m in range(64)]
C = [tuple(b-a for a,b in zip((0,)+s,s)) for s in S]
ix = {c:i for i,c in enumerate(C)}
pairs = [[(ix[tuple(j for j in u if j)],
           ix[tuple(a-j for a,j in zip(c,u) if a>j)])
          for u in product(*(range(a+1) for a in c))] for c in C]
unit = (1,)+(0,)*63
zero = (0,)*64

def mul(A,B):
    return tuple(sum(A[i]*B[j] for i,j in p) for p in pairs)

@lru_cache(None)
def U(h,n):
    return tuple(0 if s and s[-1]>h else
                 prod(comb(n-i,j-i) for i,j in zip((0,)+s,s) if j<h)
                 for s in S)

def gamma(f):
    b=list(f)
    for i in range(6):
        for m in range(64):
            if m & (1<<i):
                b[m]-=b[m^(1<<i)]
    g=[0]*4
    for s in range(32):
        if not (s & (s<<1)):
            g[s.bit_count()]+=b[63^s]
    return tuple(g)

def forms(g):
    a,b,c,d=g
    return (d, a-b+c-d, -512*a+64*b-8*c+d, a)

# Independent definition-level verification. For a strict flag composition c,
# mu^rev * zeta has weight (-1)^len(c) x^(sum(c)-last) (x^last-1).
# Sign-twist and reduce it, then compute the negative inverse by convolution.
for x in range(7):
    @lru_cache(None)
    def H(c):
        if not c:
            return 1
        acc=0
        for j in range(len(c)):
            b=c[j:]
            w=(-1)**(sum(b)+len(b))*x**(sum(b)-b[-1])*sum(x**i for i in range(b[-1]))
            acc+=H(c[:j])*w
        return acc
    for m,c in enumerate(C):
        f=tuple(int(i==m) for i in range(64))
        g=gamma(f)
        assert H(c+(7-sum(c),))==sum(v*x**i*(1+x)**(6-2*i) for i,v in enumerate(g))
print('Definition-level identity checked for all 64 flag coefficients at seven exact x values.')

# Check every pair of uniform ranks, not only (3,5). Ranks >=7 can
# be replaced by 7 since the overall computation uses only ranks <=6.
data=[]
num=0
for h,l in combinations_with_replacement(range(1,8),2):
    if h+l<7:
        continue
    num+=1
    grid=list(product(range(h),range(l)))
    A={(i,j):forms(gamma(mul(U(h,h+i),U(l,l+j)))) for i,j in grid}
    for axis,deg in enumerate((h-1,l-1)):
        for t in range(1,deg+1):
            for p in reversed(grid):
                if p[axis]>=t:
                    q=(p[0]-1,p[1]) if axis==0 else (p[0],p[1]-1)
                    A[p]=tuple(a-b for a,b in zip(A[p],A[q]))
    assert all(v>0 for v in A[0,0])
    data.extend(v for v in A.values() if any(v))
print('All two-block rank pairs: pairs, nonzero Newton vectors, component minima, negative counts:',
      num,len(data),tuple(map(min,zip(*data))),tuple(sum(t<0 for t in a) for a in zip(*data)),flush=True)

# Allow singleton-line clusters, too. At the root a full cluster has rank 4
# and a loose line has rank 2. The three minimal configurations of rank >=7
# have (full clusters, loose lines)=(2,0),(1,2),(0,4).
def cap4(A):
    return tuple(A[m] if m<8 else A[m^8] if m<16 else 0 for m in range(64))
def sub(A,B):
    return tuple(a-b for a,b in zip(A,B))
@lru_cache(None)
def val(A):
    return min((m.bit_length() for m,a in enumerate(A) if a),default=7)

L=U(2,2)
D=sub(U(2,3),L)
P=sub(L,unit)
K=cap4(mul(L,L))
mods=set()
for i,b,c in product(range(3),range(4),range(4)):
    if 1<=i+b+c<=3:
        mods.add(cap4(reduce(mul,[L]*(2-i)+[D]*(i+c)+[P]*b,unit)))
mods.discard(zero)
assert all(val(A)>=1 for A in mods)
full=[K]+sorted(mods)
loose=[L,D]
optional=mods|{sub(K,unit),P,D}
level=set()
for p,q in [(2,0),(1,2),(0,4)]:
    for a in combinations_with_replacement(full,p):
        for b in combinations_with_replacement(loose,q):
            level.add(reduce(mul,a+b,unit))
level.discard(zero)
for i in range(7):
    rows=[forms(gamma(A)) for A in level]
    print('Heterogeneous full/loose lines: optional factors, term count, minima, negative counts:',
          i,len(level),tuple(map(min,zip(*rows))),tuple(sum(t<0 for t in v) for v in zip(*rows)),flush=True)
    if i<6:
        level={mul(A,B) for A in level for B in optional if val(A)+val(B)<=6}-{zero}
```
