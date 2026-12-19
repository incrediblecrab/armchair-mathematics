```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, prod
from sympy import factorint

# Scan PSL_d(q), d >= 3, in three families of actions: k-spaces,
# unordered equal-dimensional direct decompositions, and prime-degree
# extension-field structures. Count using GL classes contained in SL;
# splitting a GL class in SL cannot change its fixed-point status here.
cap = 4095

@lru_cache(None)
def parts(n, least=1):
    if n == 0:
        return ((),)
    return tuple((i,)+p for i in range(least,n+1) for p in parts(n-i,i))

def gl(d,q):
    return prod(q**d-q**i for i in range(d))

def grass(d,k,q):
    return prod(q**(d-i)-1 for i in range(k))//prod(q**(k-i)-1 for i in range(k))

def scan(d,q,p):
    from math import factorial
    GL = gl(d,q)
    z = gcd(d,q-1)
    SL = GL//(q-1)
    N = SL//z
    par = {k:grass(d,k,q) for k in range(1,d//2+1) if grass(d,k,q)<=cap}
    dec,ext = {},{}
    for t in range(2,d+1):
        if d%t:
            continue
        b = d//t
        n = GL//(gl(b,q)**t*factorial(t))
        if n<=cap:
            dec[t] = n
        if len(factorint(t))==1 and t in factorint(t):
            n = GL//(t*gl(b,q**t))
            if n<=cap:
                ext[t] = n
    assert par

    # An irreducible polynomial with nonzero constant term is indexed by
    # a q-Frobenius orbit of exponents in F_(q^e)^*. Choose compatible
    # generators in the algebraic closure, so its root norm exponent is
    # j mod (q-1). The integer j is the least exponent in this orbit.
    polys = {}
    for e in range(1,d+1):
        m = q**e-1
        vis = bytearray(m)
        pp = []
        for j in range(m):
            if vis[j]:
                continue
            a,n = j,0
            while not vis[a]:
                vis[a] = 1
                n += 1
                a = a*q%m
            if n==e:
                pp.append(j)
        polys[e] = pp

    @lru_cache(None)
    def primary(e,lam):
        mult = Counter(lam)
        col2 = sum(sum(i>=j for i in lam)**2 for j in range(1,max(lam)+1))
        tri = sum(c*(c+1)//2 for c in mult.values())
        return q**(e*(col2-tri))*prod(q**(e*j)-1
                   for c in mult.values() for j in range(1,c+1))

    def types(n,det_one):
        stack = []
        def rec(left,emin,imin,det,cen,sub):
            if not left:
                if not det_one or det%(q-1)==0:
                    yield tuple(stack),cen,sub
                return
            for e in range(emin,left+1):
                pp = polys[e]
                for i in range(imin if e==emin else 0,len(pp)):
                    j = pp[i]
                    subs = sub
                    for m in range(1,left//e+1):
                        subs |= subs<<e
                        rem = left-m*e
                        de = det+m*j
                        if not rem and det_one and de%(q-1):
                            continue
                        for lam in parts(m):
                            stack.append((e,j,lam))
                            yield from rec(rem,e,i+1,de,cen*primary(e,lam),subs)
                            stack.pop()
        yield from rec(n,1,0,0,1,1)

    def flat(tp):
        return tuple((e,j,s) for e,j,lam in tp for s in lam)

    @lru_cache(None)
    def blocktypes(b):
        return tuple(flat(tp) for tp,cen,sub in types(b,False))

    @lru_cache(None)
    def preimages(r):
        ans = defaultdict(list)
        for k in range(1,d+1):
            m = q**k-1
            for j in polys[k]:
                a = j*r%m
                e = next(e for e in range(1,k+1) if k%e==0 and a*(q**e-1)%m==0)
                if e*r>d:
                    continue
                u = a*(q**e-1)//m
                f = min(u*q**i%(q**e-1) for i in range(e))
                ans[e,f].append((k,j))
        return ans

    @lru_cache(None)
    def cycletypes(b,r):
        if r==1:
            return blocktypes(b)
        pa = 1
        while r%(pa*p)==0:
            pa *= p
        res = set()
        for tp in blocktypes(b):
            # A cycle of r blocks with return matrix A substitutes X^r
            # in each elementary divisor of A, including inseparability.
            cy = tuple(sorted((k,u,s*pa) for e,j,s in tp
                              for k,u in preimages(r)[e,j]))
            assert sum(k*s for k,u,s in cy)==r*b
            res.add(cy)
        return res

    wreath = {}
    for t in dec:
        allowed = set()
        for lengths in parts(t):
            for terms in product(*(cycletypes(d//t,r) for r in lengths)):
                allowed.add(tuple(sorted(v for term in terms for v in term)))
        wreath[t] = allowed

    # For prime t, a semilinear element outside GL_(d/t)(q^t)
    # cyclically permutes the t summands after scalar extension. Its
    # return matrix is a Shintani norm, ranging over GL_(d/t)(q)
    # classes, so these cosets give exactly cycletypes(d/t,t).
    semilin = {t:set(cycletypes(d//t,t)) for t in ext}
    Ds = Counter()
    total = cnt = 0
    for tp,cen,sub in types(d,True):
        assert GL%cen==0
        size = GL//cen
        total += size
        cnt += 1
        for k in par:
            if not (sub>>k)&1:
                Ds["space",k] += size
        if dec or ext:
            key = flat(tp)
            for t in dec:
                if key not in wreath[t]:
                    Ds["blocks",t] += size
            for t in ext:
                # Restriction of scalars repeats each Jordan block
                # t/gcd(t,e) times for an irreducible of degree e.
                linear = all(c%(t//gcd(t,e))==0 for e,j,lam in tp
                             for c in Counter(lam).values())
                if not linear and key not in semilin[t]:
                    Ds["extension",t] += size
    assert total==SL,(d,q,total,SL)
    rows = []
    for kind,params in [("space",par),("blocks",dec),("extension",ext)]:
        for i,n in params.items():
            ds = Ds[kind,i]
            assert ds%z==0
            D = ds//z
            rows.append((Fraction(D,N),d,q,kind,i,n,N,D,325*D-89*N,cnt))
    return rows

rows = []
for d in range(3,13):
    qq = [q for q in range(2,64) if (q**d-1)//(q-1)<=cap and len(factorint(q))==1]
    batch = []
    for q in qq:
        batch.extend(scan(d,q,next(iter(factorint(q)))))
    rows.extend(batch)
    print("d",d,"q",qq,"actions (dual k-spaces counted once)",len(batch),
          "minimum",str(min(batch)[0]),flush=True)
for kind in ("space","blocks","extension"):
    rr = [r for r in rows if r[3]==kind]
    print("family",kind,"tested",len(rr),"minimizers",
          [r[1:9] for r in rr if r[0]==min(x[0] for x in rr)])
print("Rows: (delta,d,q,action,k or number of blocks or field degree,"
      " permutation degree,|PSL|,D,margin,GL classes inside SL)")
for row in rows:
    if row[3]!="space" or row[4]>=3 or row[0]<=Fraction(2,7):
        print(tuple(str(x) if isinstance(x,Fraction) else x for x in row))
print("total tested",len(rows),"negative margins",sum(r[8]<0 for r in rows),
      "exact class sums verified for",len({(r[1],r[2]) for r in rows}),"groups")
```
