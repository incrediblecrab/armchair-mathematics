```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import product
from math import factorial, gcd, prod
from sympy import factorint, isprime

cap = 4095

@lru_cache(None)
def U(d,q):
    return q**(d*(d-1)//2)*prod(q**i-(-1)**i for i in range(1,d+1))

@lru_cache(None)
def partitions(n,lo=1):
    if n==0:
        return ((),)
    return tuple((i,)+p for i in range(lo,n+1) for p in partitions(n-i,i))

def degrees(d,q):
    out = {}
    flags = 1
    for k in range(1,d//2+1):
        m = d-2*(k-1)
        flags *= (q**m-(-1)**m)*(q**(m-1)-(-1)**(m-1))//(q*q-1)
        flagden = prod((q**(2*i)-1)//(q*q-1) for i in range(1,k+1))
        assert flags%flagden==0
        out["isotropic",k] = flags//flagden
        out["nondegenerate",k] = U(d,q)//(U(k,q)*U(d-k,q))
    for t in range(2,d+1):
        if d%t==0:
            out["orthogonal blocks",t] = U(d,q)//(U(d//t,q)**t*factorial(t))
    if d%2 and isprime(d):
        out["unitary Singer normalizer",d] = U(d,q)//(d*(q**d+1))
    return {k:n for k,n in out.items() if 1<n<=cap}

def scan(d,q,p,deg):
    # Eigenvalues of a unitary matrix come in orbits under alpha -> alpha^(-q).
    # An orbit of odd length e is a self-dual irreducible of degree e over F_q²;
    # an even orbit consists of two dual irreducibles of degree e/2.
    polys = {}
    for e in range(1,d+1):
        m = q**e-(-1)**e
        seen = bytearray(m)
        pp = []
        for j in range(m):
            if seen[j]:
                continue
            x,h = j,0
            while not seen[x]:
                seen[x]=1
                h+=1
                x=-q*x%m
            if h==e:
                pp.append(j)
        polys[e] = pp

    @lru_cache(None)
    def cen(e,lam):
        mult = Counter(lam)
        col2 = sum(sum(i>=j for i in lam)**2 for j in range(1,max(lam)+1))
        tri = sum(c*(c+1)//2 for c in mult.values())
        return q**(e*(col2-tri))*prod(q**(e*j)-(-1)**(e*j)
                                          for c in mult.values() for j in range(1,c+1))
    def types(n,special):
        stack = []
        def rec(left,emin,imin,det,c):
            if not left:
                if not special or det%(q+1)==0:
                    yield tuple(stack),c
                return
            for e in range(emin,left+1):
                for i in range(imin if e==emin else 0,len(polys[e])):
                    j = polys[e][i]
                    for h in range(1,left//e+1):
                        dt = det+(-1)**(e+1)*j*h
                        if special and left==e*h and dt%(q+1):
                            continue
                        for lam in partitions(h):
                            stack.append((e,j,lam))
                            yield from rec(left-e*h,e,i+1,dt,c*cen(e,lam))
                            stack.pop()
        yield from rec(n,1,0,0,1)

    def flat(tp):
        return tuple((e,j,s) for e,j,lam in tp for s in lam)
    @lru_cache(None)
    def blocktypes(b):
        return tuple(flat(tp) for tp,c in types(b,False))
    @lru_cache(None)
    def roots(r):
        ans = defaultdict(list)
        for k in range(1,d+1):
            m = q**k-(-1)**k
            for j in polys[k]:
                x = j*r%m
                e = next(e for e in range(1,k+1)
                         if k%e==0 and x*(q**e-(-1)**e)%m==0)
                if e*r>d:
                    continue
                me = q**e-(-1)**e
                u = x*me//m
                f = min(u*(-q)**i%me for i in range(e))
                ans[e,f].append((k,j))
        return ans
    @lru_cache(None)
    def cycletypes(b,r):
        if r==1:
            return set(blocktypes(b))
        pa = 1
        while r%(pa*p)==0:
            pa *= p
        res = set()
        for tp in blocktypes(b):
            # Characteristic module of an r-cycle of blocks: substitute X^r
            # in each elementary divisor of its return map.
            key = tuple(sorted((k,u,s*pa) for e,j,s in tp for k,u in roots(r)[e,j]))
            assert sum(k*s for k,u,s in key)==r*b
            res.add(key)
        return res
    wreath = {}
    for kind,t in deg:
        if kind=="orthogonal blocks":
            keys = set()
            for lengths in partitions(t):
                for chunks in product(*(cycletypes(d//t,r) for r in lengths)):
                    keys.add(tuple(sorted(v for chunk in chunks for v in chunk)))
            wreath[t] = keys
    singer = ("unitary Singer normalizer",d) in deg
    if singer:
        # A nonidentity field automorphism cyclically permutes the d
        # eigenlines over the algebraic closure, with arbitrary unitary
        # scalar return norm. Here d is an odd prime.
        semilinear = cycletypes(1,d)

    z = gcd(d,q+1)
    SU = U(d,q)//(q+1)
    N = SU//z
    totals = Counter()
    total = cnt = 0
    for tp,c in types(d,True):
        assert U(d,q)%c==0
        size = U(d,q)//c
        total += size
        cnt += 1
        iso,nd = 1,1
        for e,j,lam in tp:
            h = sum(lam)
            # In a self-dual primary component the unipotent part fixes
            # a maximal isotropic flag in U_h(q^e) (it lies in a Sylow
            # p-subgroup). In a dual pair use a composition flag on one side.
            inc,maxsteps = (e,h//2) if e%2 else (e//2,h)
            for _ in range(maxsteps):
                iso |= iso<<inc
            # A nondegenerate invariant summand has an invariant orthogonal
            # complement, so Jordan blocks, paired with duals where needed,
            # must be allocated whole. Unitary class uniqueness gives sufficiency.
            for s in lam:
                nd |= nd<<(e*s)
        key = flat(tp)
        for label in deg:
            kind,k = label
            if kind=="isotropic":
                fixed = (iso>>k)&1
            elif kind=="nondegenerate":
                fixed = (nd>>k)&1
            elif kind=="orthogonal blocks":
                fixed = key in wreath[k]
            else:
                e,j,lam = tp[0]
                linear = len(tp)==1 and d%e==0 and lam==(1,)*(d//e)
                fixed = linear or key in semilinear
            if not fixed:
                totals[label] += size
    assert total==SU,(d,q,total,SU)
    rows = []
    for (kind,k),n in deg.items():
        D,r = divmod(totals[kind,k],z)
        assert r==0
        rows.append((Fraction(D,N),d,q,kind,k,n,N,D,325*D-89*N,cnt))
    return rows

rows = []
for d in range(3,14):
    for q in range(2,65):
        fac = factorint(q)
        if len(fac)!=1 or (d,q)==(3,2):
            continue
        deg = degrees(d,q)
        if deg:
            result = scan(d,q,next(iter(fac)),deg)
            rows.extend(result)
            print("PSU",d,q,"actions",len(result),"GU classes inside SU",result[0][-1],
                  "class sum",result[0][6]*gcd(d,q+1),"min",min(result)[0],flush=True)

for kind in sorted({r[3] for r in rows}):
    subset = [r for r in rows if r[3]==kind]
    print("family",kind,"actions",len(subset),"minimum",min(subset))
print("(delta,d,q,kind,k,degree,|G|,D,margin,GU classes inside SU)")
for r in rows:
    print(tuple(str(x) if isinstance(x,Fraction) else x for x in r))
print("total",len(rows),"negative margins",sum(r[8]<0 for r in rows))
```
