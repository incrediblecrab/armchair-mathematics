```python
from collections import Counter
from functools import cache
from itertools import product
from math import gcd
from time import monotonic

# Type (c,m,A): c common axes, m plane blocks, A sorted triples of
# (singleton axes in U_i, pair-only axes in the other two spaces).
def rank(T):
    c,m,A = T
    return c + 2*m + sum(a+b for a,b in A)

def targets(r):
    for m in range(r//2+1):
        for c in range(r-2*m+1):
            n = r-2*m-c
            for s in range(n+1):
                for a in range(s+1):
                    for b in range(s-a+1):
                        d = s-a-b
                        if not a <= b <= d:
                            continue
                        for u in range(n-s+1):
                            for v in range(n-s-u+1):
                                A = ((a,u),(b,v),(d,n-s-u-v))
                                if A[0] <= A[1] <= A[2]:
                                    yield (c,m,A)

def primitive(a):
    while a and not a[-1]:
        a.pop()
    if a:
        g = gcd(*a)
        if g > 1:
            a = [v//g for v in a]
    return a

def sturm(g):
    a = primitive(list(g))
    b = primitive([i*a[i] for i in range(1,len(a))])
    seq = [a]
    while b:
        seq.append(b)
        # Positive scaling at every pseudo-division preserves Sturm signs.
        bp = b if b[-1] > 0 else [-v for v in b]
        rem = a[:]
        while len(rem) >= len(bp):
            off = len(rem)-len(bp)
            h = gcd(rem[-1],bp[-1])
            v,u = bp[-1]//h,rem[-1]//h
            rem = [v*w for w in rem]
            for j,w in enumerate(bp):
                rem[off+j] -= u*w
            rem = primitive(rem)
        a,b = b,[-v for v in rem]
    def var(values):
        signs = [w>0 for w in values if w]
        return sum(i!=j for i,j in zip(signs,signs[1:]))
    return (len(seq[0])-len(seq[-1]),
            var(p[-1]*(-1)**(len(p)-1) for p in seq),
            var(p[0] for p in seq))

# Encode a gamma polynomial by its value at B. Each coefficient of a
# rank-j flat sum is <= the number of ambient complete flags (Thm 4.9).
B = 1 << 224
P = [1,1]
for i in range(2,15):
    P.append(P[-1]-B*P[-2])

def unpack(v,d):
    assert v >= 0
    ans = []
    for _ in range(d+1):
        v,w = divmod(v,B)
        ans.append(w)
    assert not v
    return tuple(ans)

def search(q):
    pw = [q**i for i in range(15)]
    lines = [(w-1)//(q-1) for w in pw]
    flags = 1
    for h in lines[1:]:
        flags *= h
    assert flags < B

    @cache
    def plane_cases(m,p):
        # p marks pair-only blocks on which the functional is nonzero.
        # Image of the relations under coordinatewise evaluation lies in
        # y1+y2+y3=0. Each active pair contributes its coordinate-zero line.
        k = p.bit_count()
        forced = 0 if not p else 7^p if k==1 else 7
        out = Counter({(min(k,2),forced):1})
        n = pw[m]-1
        if n:
            for z in (1,2,4,7):
                mult = n if z!=7 else (q-2)*n
                ell = 1 if not p or (k==1 and p==z) else 2
                out[ell, forced | (7^z if z!=7 else 7)] += mult
            out[2,7] += n*(pw[m]-q)
        assert sum(out.values()) == pw[2*m]
        return tuple((ell,f,w) for (ell,f),w in out.items() if w)

    def children(T):
        c,m,A = T
        r = rank(T)
        out = Counter()
        if c:
            out[c-1,m,A] += (pw[c]-1)*pw[r-c]
        for p in range(8):
            w = 1
            for i,(a,b) in enumerate(A):
                if p>>i&1:
                    w *= pw[b]-1
            if not w:
                continue
            for ell,f,v in plane_cases(m,p):
                w0 = w*v
                for i,(a,b) in enumerate(A):
                    if f>>i&1:
                        w0 *= pw[a]
                free = 7^f
                z = free
                while True:
                    hit = z|f
                    if hit:
                        ways = w0
                        for i,(a,b) in enumerate(A):
                            if z>>i&1:
                                ways *= pw[a]-1
                        if ways:
                            A1 = tuple(sorted(
                                (a+ell-((p>>i)&1)-((hit>>i)&1), b-((p>>i)&1))
                                for i,(a,b) in enumerate(A)))
                            U = (c,m+p.bit_count()-ell,A1)
                            assert min(x for pair in A1 for x in pair)>=0 and U[1]>=0
                            assert rank(U)==r-hit.bit_count()+ell < r
                            out[U] += ways
                    if not z:
                        break
                    z = (z-1)&free
        assert sum(out.values()) == pw[r]-1
        assert all(w%(q-1)==0 for w in out.values())
        return [(U,w//(q-1)) for U,w in out.items()]

    @cache
    def table(T):
        # vals[j] = sum of normalized dual augmented polynomials over
        # spanned j-subspaces. A nonspanned hyperplane contributes all flats
        # inside its induced span, but no flat at the hyperplane's dimension.
        r = rank(T)
        if not r:
            return (1,),1
        vals = [0]*r
        for U,w in children(T):
            for j,h in enumerate(table(U)[0]):
                vals[j] += w*h
        aug = chow = 0
        for j,h in enumerate(vals):
            i = r-j
            vals[j],rem = divmod(h,lines[i])
            assert rem == 0
            h = vals[j] if i&1 else -vals[j]
            aug += h*P[i]
            chow += h*P[i-1]
        assert vals[0]==1
        return tuple(vals+[aug]),chow

    t0 = monotonic()
    for priority in (True,False):
        for r in range(9,15):
            hist = Counter()
            example = (1,1,((1,1),(1,1),(1,1)))
            for T in targets(r):
                c,m,A = T
                if bool(m and all(b for a,b in A)) != priority:
                    continue
                g = unpack(table(T)[1],(r-1)//2)
                assert g[0]>0
                sf,vm,v0 = sturm(g)
                hist[sf,vm,v0] += 1
                if vm-v0 != sf:
                    print("CANDIDATE",q,r,T,g,(sf,vm,v0),flush=True)
                    return False
                if T == example:
                    print("reference q,r,type,gamma,Sturm:",q,r,T,g,(sf,vm,v0),flush=True)
            print("q,priority,r,hist,seconds:",q,priority,r,dict(hist),
                  round(monotonic()-t0,1),flush=True)
    table.cache_clear()
    plane_cases.cache_clear()
    return True

for q in (2,3):
    if not search(q):
        break
```
