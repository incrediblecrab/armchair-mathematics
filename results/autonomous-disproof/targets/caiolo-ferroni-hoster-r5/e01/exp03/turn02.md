```python
from functools import cache
from itertools import product, combinations_with_replacement
from math import comb

# Cover unbounded dimensions by n=m or n>m using X=[n-m]_q >= 0.
# Compute the coefficients of ([r-1]_q!)^2 * Delta in these X's and w=q-2.
# Pack only the w coordinate; below we bound every signed digit before decoding.
B = 1 << 512
Q = B + 2

@cache
def qi(n,q):
    return (q**n-1)//(q-1)

@cache
def fac(n,q):
    return 1 if n == 0 else fac(n-1,q)*qi(n,q)

@cache
def gb(n,k,q):
    return fac(n,q)//(fac(k,q)*fac(n-k,q))

@cache
def flags(U,q):
    k = sum(U)
    f = [1]+[0]*((1 << max(0,k-1))-1)
    D,I,J = U
    for V in product(*(range(n+1) for n in U)):
        e,i,j = V
        l = sum(V)
        if not 0 < l < k:
            continue
        N = gb(D,e,q)*gb(I,i,q)*gb(J,j,q)*q**((D-e)*(i+j))
        for mask,v in enumerate(flags(V,q)):
            f[(1 << (l-1))+mask] += N*v
    return tuple(f)

@cache
def weights(r):
    full = (1 << (r-1))-1
    stable = [s for s in range(1 << (r-2)) if not (s & (s>>1))]
    return [[sum((-1)**((full^s).bit_count()-m.bit_count())
                 for s in stable if s.bit_count()==h and not (s&m))
             for m in range(full+1)] for h in range(3)]

@cache
def local(r,V,q,absolute=False):
    k = sum(V)
    bit = 1 << (k-1) if k else 0
    f = flags(V,q)
    return tuple(sum((abs(row[bit+m]) if absolute else row[bit+m])*v
                     for m,v in enumerate(f)) for row in weights(r))

def mul1(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c

@cache
def falling(n,k,free):
    p = [1]
    for j in range(k):
        p = mul1(p,[qi(n-j,Q),Q**(n-j)] if free else [qi(n-j,Q)])
    return p

def coefficient_box(r,ns,free):
    K = r-1
    G = [{},{},{}]
    major = [0]*3
    # At w=1 and all dimension variables=1, free n becomes n+1.
    ns3 = tuple(n+int(f) for n,f in zip(ns,free))
    for V in product(*(range(min(K,n)+1) for n in ns)):
        e,i,j = V
        if sum(V)>K:
            continue
        D,I,J = ns
        # The factorial quotient is a Gaussian multinomial times [K-|V|]_q!,
        # so its coefficients are nonnegative even before shifting q.
        C,rem = divmod(fac(K,Q),fac(e,Q)*fac(i,Q)*fac(j,Q))
        assert not rem
        C *= Q**((D-e)*(i+j))
        X,Y,Z = (falling(n,k,f) for n,k,f in zip(ns,V,free))
        if free[0]:
            X = mul1(X,[comb(i+j,h)*(Q-1)**h for h in range(i+j+1)])
        A = local(r,V,Q)
        for x,c in enumerate(X):
            for y,d in enumerate(Y):
                for z,b in enumerate(Z):
                    idx = (x,y,z)
                    val = C*c*d*b
                    for g,h in zip(G,A):
                        g[idx] = g.get(idx,0)+val*h
        d3,a3,b3 = ns3
        N3 = fac(K,3)*gb(d3,e,3)*gb(a3,i,3)*gb(b3,j,3)*3**((d3-e)*(i+j))
        for h,v in enumerate(local(r,V,3,True)):
            major[h] += N3*v
    # Coefficient l1 bound via the unsigned flag expression at (w,X,Y,Z)=1.
    bound = major[1]**2+4*major[0]*major[2]
    assert 2*bound < B
    H = {}
    for u,v,mult in [(G[1],G[1],1),(G[0],G[2],-4)]:
        for (x,y,z),a in u.items():
            for (i,j,k),b in v.items():
                key = (x+i,y+j,z+k)
                H[key] = H.get(key,0) + mult*a*b
    negative = terms = 0
    lowest = None
    constant = None
    for key,p in H.items():
        degree = 0
        while p:
            a = (p+B//2)%B-B//2
            assert abs(a)<=bound
            if key==(0,0,0) and degree==0:
                constant=a
            if a:
                terms += 1
                negative += int(a<0)
                lowest = a if lowest is None else min(lowest,a)
            p = (p-a)//B
            degree += 1
    assert constant is not None and constant > 0
    return terms,negative,lowest,constant

for r in (5,6):
    m=r-1
    # The value m in the box label denotes the entire range [m,infinity).
    ds = range(1,m+1) if r==5 else [2]
    ab = range(1 if r==5 else 2,m+1)
    boxes = [(d,a,b) for d in ds for a,b in combinations_with_replacement(ab,2)
             if d+a+b>=r]
    bad=[]
    total=0
    lo=None
    for U in boxes:
        t,neg,c,c0=coefficient_box(r,U,tuple(v==m for v in U))
        total+=t
        if neg:
            bad.append((U,neg))
        lo=c if lo is None else min(lo,c)
        if (r,U)==(5,(1,2,2)):
            assert c0==fac(4,2)**2*256000
    print("rank",r,"threshold",m,"boxes",len(boxes),"total nonzero coefficients",total,
          "minimum",lo,"boxes with negative coefficients",bad,flush=True)
```
