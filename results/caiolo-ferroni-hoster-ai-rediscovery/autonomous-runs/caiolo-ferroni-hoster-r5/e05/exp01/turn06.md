```python
from functools import cache, reduce
from math import comb, gcd

@cache
def gaussian(n, k, q):
    if k < 0 or k > n:
        return 0
    if k == 0:
        return 1
    return gaussian(n-1, k, q) + q**(n-k)*gaussian(n-1, k-1, q)

@cache
def spanning(h, k, s):
    if k < h:
        return 0
    return sum(gaussian(h,j,s) * (-1)**(h-j) * s**comb(h-j,2)
               * comb((s**j-1)//(s-1),k) for j in range(h+1))

@cache
def subsets(h, k, delta, s):
    return sum(gaussian(h,j,s)*spanning(j,k,s)
               for j in range(max(0,k-delta+1),min(k,h)+1))

def incidence_H(a, b, q, s):
    # A proper type (i,k) need not be an automorphism orbit: it suffices
    # that the numbers of subflats of all lower types are constant.
    types = [(i,k) for i in range(a) for k in range(a+b-i)
             if subsets(b,k,a-i,s)]
    types += [(a,h) for h in range(b+1)]
    types.sort(key=lambda t:(sum(t),t))
    ranks = list(map(sum,types))
    N = len(types)
    assert types[0] == (0,0) and types[-1] == (a,b)
    Z = [[0]*N for _ in types]
    U = [[0]*N for _ in types]
    H = []
    for I,(i,k) in enumerate(types):
        for J,(u,v) in enumerate(types[:I+1]):
            if i < a:
                n = gaussian(i,u,q)*comb(k,v) if v <= k else 0
            elif u == a:
                n = gaussian(k,v,s)
            else:
                n = gaussian(a,u,q)*subsets(k,v,a-u,s)
            Z[I][J] = n
        assert Z[I][I] == 1
        U[I][I] = 1
        for K in range(I):
            if (n := Z[I][K]):
                for J in range(K+1):
                    U[I][J] -= n*U[K][J]
        if I == 0:
            H.append([1])
            continue

        # On vectors indexed by upper endpoints, convolution acts in
        # reverse order. Thus chi^rev = mu^rev * zeta acts as Z U^rev.
        rev = [[0]*(ranks[I]-ranks[J]+1) for J in range(I)]
        for K in range(I+1):
            if (n := Z[I][K]):
                for J in range(min(I,K+1)):
                    rev[J][ranks[K]-ranks[J]] += n*U[K][J]
        hi = [0]*ranks[I]
        for J,f in enumerate(rev):
            assert sum(f) == 0
            sign = (-1)**(ranks[I]-ranks[J])
            coef = 0
            for m,cm in enumerate(f[:-1]):
                coef -= sign*cm  # coefficient after exact division by x-1
                if coef:
                    for l,v in enumerate(H[J]):
                        hi[m+l] += coef*v
        assert hi == hi[::-1] and hi[0] == (-1)**ranks[I]*U[I][0] > 0
        H.append(hi)
    return H[-1], N

def gamma(h):
    n = len(h)-1
    rem = list(h)
    g = []
    for k in range(n//2+1):
        c = rem[k]
        g.append(c)
        for j in range(n-2*k+1):
            rem[k+j] -= c*comb(n-2*k,j)
    assert not any(rem)
    return g

def primitive(f):
    while f and not f[-1]:
        f.pop()
    if not f:
        return []
    g = reduce(gcd,f)
    return [c//abs(g) for c in f]

def certificate(f):
    p = primitive(list(f))
    q = primitive([i*p[i] for i in range(1,len(p))])
    seq = [p]
    while q:
        seq.append(q)
        rem = p[:]
        while len(rem) >= len(q):
            h = len(rem)-len(q)
            c = rem[-1]*(1 if q[-1]>0 else -1)
            rem = [v*abs(q[-1]) for v in rem]
            for j,v in enumerate(q):
                rem[j+h] -= c*v
            rem = primitive(rem)
        p,q = q,[-v for v in rem]
    def var(arr):
        s = [x>0 for x in arr if x]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return (len(seq[-1])-1, var([f[-1]*(-1)**(len(f)-1) for f in seq]),
            var([f[0] for f in seq]), var([f[-1] for f in seq]))

assert incidence_H(1,2,2,2)[0] == [3,11,3]
count = 0
for q,s in ((2,2),(2,3),(3,2),(4,32),(32,4)):
    for r in range(9,15):
        for a in range(3,r-2):
            b = r-a
            h,nt = incidence_H(a,b,q,s)
            g = gamma(h)
            assert certificate(g) == (0,(r-1)//2,0,0)
            count += 1
            if (a,b,q,s) in ((4,5,2,3),(11,3,3,2)):
                ch = certificate(h)
                assert ch == (0,r-1,0,0)
                print("direct inverse (a,b,q,s)",(a,b,q,s),"types",nt,
                      "gamma",g,"gcd degree and H Sturm variations",ch,flush=True)
                if (a,b)==(4,5):
                    assert tuple(g)==(1940410291248,484957765687932,7441960133989044,
                                      15748911350905986,2748991585086846)
                else:
                    print("floor(10000*R_3)",10000*g[3]**2//(g[2]*g[4]),flush=True)
print("independent defining-inverse cases passing",count)
```
