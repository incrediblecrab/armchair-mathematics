```python
from functools import cache
from itertools import product
from collections import Counter, defaultdict
from math import comb, gcd
from time import monotonic

@cache
def gb(q, n, k):
    if not 0 <= k <= n:
        return 0
    if k == 0 or k == n:
        return 1
    return gb(q, n-1, k-1) + q**k * gb(q, n-1, k)

def size(s, m, j):
    return m * ((s**j-1)//(s-1))

@cache
def ext(s, m, j, k, l, u):
    # Inside one fixed l-space containing span(Y), impose exact target span.
    if l < j or u < k or l-j > u-k or u > size(s,m,l):
        return 0
    return sum(gb(s,l-j,h-j) * (-1)**(l-h) * s**comb(l-h,2)
               * comb(size(s,m,h)-k,u-k) for h in range(j,l+1))

@cache
def admissible(s, m, l, k, minspan):
    if minspan <= 0:
        return comb(size(s,m,l),k)
    return sum(gb(s,l,j)*ext(s,m,0,0,j,k)
               for j in range(minspan,min(l,k)+1))

def axpy(dst, c, src):
    for h,v in enumerate(src):
        dst[h] += c*v

def finish(n, levels, chow):
    # Bottom row of A^{-1}, or of A^{-1}Z after eliminating its diagonal term.
    out = [0]*(n+2)
    for h, row in enumerate(levels):
        gap = n-h
        sign = 1 if gap % 2 else -1
        length = gap+1-int(chow)
        for t,v in enumerate(row):
            out[t] += sign*v
            out[t+length] -= sign*v
    for t in range(1,n+1):
        out[t] += out[t-1]
    return tuple(out[:n+1-int(chow)])

@cache
def lower_aug(q,i,k):
    # Below a lower flat the interval is Sub(F_q^i) x Boolean(k).
    n = i+k
    if n == 0:
        return (1,)
    rows = [[0]*(h+1) for h in range(n)]
    for p in range(i+1):
        for u in range(k+1):
            if p+u < n:
                axpy(rows[p+u],gb(q,i,p)*comb(k,u),lower_aug(q,p,u))
    return finish(n,rows,False)

def bottom_sweep(a,bmax,q,s,m):
    upper_aug = []
    for l in range(bmax+1):
        n = a+l
        rows = [[0]*(h+1) for h in range(n)]
        for i in range(a):
            for k in range(min(n-i-1,size(s,m,l))+1):
                c = gb(q,a,i)*admissible(s,m,l,k,max(0,i+k-a+1))
                if c:
                    axpy(rows[i+k],c,lower_aug(q,i,k))
        for j,F in enumerate(upper_aug):
            axpy(rows[a+j],gb(s,l,j),F)
        upper_aug.append(finish(n,rows,False))
        yield l,finish(n,rows,True)

def rank_table(cols,p):
    def rank(mask):
        basis = {}
        for e,v in enumerate(cols):
            if not (mask >> e) & 1:
                continue
            w = list(v)
            for i,u in sorted(basis.items()):
                c = w[i]
                w = [(x-c*y)%p for x,y in zip(w,u)]
            i = next((i for i,c in enumerate(w) if c),None)
            if i is not None:
                z = pow(w[i],-1,p)
                basis[i] = [(z*x)%p for x in w]
        return len(basis)
    return [rank(mask) for mask in range(1 << len(cols))]

def direct_check(a,b,q,s,m):
    def points(d,p):
        return [v for v in product(range(p),repeat=d)
                if next((c for c in v if c),0)==1]
    N,P = points(a,q),points(b,s)*m
    X,Y = rank_table(N,q),rank_table(P,s)
    left = len(X)-1
    R = [min(X[e&left]+(e>>len(N)).bit_count(),a+Y[e>>len(N)])
         for e in range(len(X)*len(Y))]
    bits = [1<<i for i in range(len(N)+len(P))]
    flats = sorted((e for e,v in enumerate(R)
                    if all(R[e|u]>v for u in bits if not e&u)),
                   key=R.__getitem__,reverse=True)
    typ = {e:(X[e&left],Y[e>>len(N)],
              -1 if (e&left)==left else (e>>len(N)).bit_count()) for e in flats}
    types = set(typ.values())
    def predicted(f,g):
        i,j,k = f
        p,l,u = g
        if f==g or l<j or p<i:
            return 0
        if p==a:
            return gb(s,b-j,l-j)
        return gb(q,a-i,p-i)*gb(s,b-j,l-j)*ext(s,m,j,k,l,u)
    expected = {f:Counter({g:c for g in types if (c:=predicted(f,g))})
                for f in types}
    H = {}
    for e in flats:
        strict = [w for w in H if e&w==e]
        assert Counter(typ[w] for w in strict)==expected[typ[e]]
        n = a+b-R[e]
        if n==0:
            H[e] = (1,)
            continue
        row = [0]*n+[(-1)**n]
        for w in strict:
            gap = R[w]-R[e]
            for i,z in enumerate(H[w]):
                v = (-1)**(gap+1)*z
                for h in range(i,i+gap+1):
                    row[h] += v
        assert row.pop()==0
        H[e] = tuple(row)
    assert H[0]==dict(bottom_sweep(a,b,q,s,m))[b]
    print("direct", (a,b,q,s,m), "flats",len(flats),"types",len(types),"H",H[0],flush=True)

def gamma(H):
    n = len(H)-1
    assert H==H[::-1]
    g = []
    for i in range(n//2+1):
        g.append(H[i]-sum(c*comb(n-2*j,i-j) for j,c in enumerate(g)))
    return tuple(g)

def primitive(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    d = gcd(*p)
    return [x//d for x in p]

def negrem(a,b):
    a = list(a)
    B = b[-1]
    while len(a)>=len(b):
        k = len(a)-len(b)
        c = a[-1] if B>0 else -a[-1]
        a = [abs(B)*z for z in a]
        for j,v in enumerate(b):
            a[k+j] -= c*v
        a = primitive(a)
    return [-z for z in a]

def sturm(g):
    a = primitive(g)
    deg = len(a)-1
    b = primitive([i*a[i] for i in range(1,len(a))])
    chain = [a]
    regular = True
    den = 1
    while b:
        chain.append(b)
        if len(b)==1:
            break
        if regular and len(a)==len(b)+1:
            # Signed subresultant PRS for consecutive degrees. The divisor is positive.
            A,B = a[-1],b[-1]
            BB,AB,C = B*B,A*B,B*a[-2]-A*b[-2]
            rem = []
            for i in range(len(b)-1):
                val = C*b[i]+(AB*b[i-1] if i else 0)-BB*a[i]
                z,left = divmod(val,den)
                assert left==0
                rem.append(z)
            den = BB
            if not rem[-1]:
                regular = False
                rem = primitive(rem)
        else:
            regular = False
            rem = negrem(a,b)
        a,b = b,rem
    if len(chain[-1])>1:
        from sympy import Poly, symbols
        x = symbols("x")
        S = Poly.from_list(list(reversed(g)),x).sqf_part()
        return sturm(tuple(map(int,reversed(S.all_coeffs()))))
    def var(seq):
        signs = [z>0 for z in seq if z]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    return (deg,var([(-1)**(len(p)-1)*p[-1] for p in chain]),
            var([p[0] for p in chain]),var([p[-1] for p in chain]))

for args in [(2,2,2,2,1),(2,2,2,3,2),(3,2,2,2,1),(2,3,3,2,1)]:
    direct_check(*args)

def run_grid():
    start = monotonic()
    stats = defaultdict(Counter)
    count = 0
    for a in range(2,19):
        for q,s,m in product((2,3,8,32),(2,3,8,32),(1,2,8,64)):
            for b,H in bottom_sweep(a,20-a,q,s,m):
                r = a+b
                if b<2 or r<9:
                    continue
                params = (a,b,q,s,m)
                G = gamma(H)
                cert = sturm(G)
                sf,vneg,vzero,vpos = cert
                if vneg-vpos < sf:
                    print("COUNTEREXAMPLE",params,"H ascending",H,"G ascending",G,
                          "(square-free degree,V(-inf),V(0),V(+inf))",cert,flush=True)
                    return
                assert G[0]>0 and min(G)>=0 and vneg-vzero==sf
                stats[r][cert] += 1
                count += 1
                if (a,b,q,s)==(5,4,2,3):
                    print("checkpoint",params,"G",G,"Sturm",cert,flush=True)
        print("completed a",a,"cumulative",count,"seconds",round(monotonic()-start,1),flush=True)
    print("complete grid",count)
    for r in sorted(stats):
        print("rank",r,dict(stats[r]))
run_grid()
```
