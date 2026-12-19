```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd, lcm
from sympy import divisors, factorint, totient

# Two rank-three portions of the maximal-subgroup screen. In both, the
# scalar center is trivial. Use rational canonical forms rather than
# identifying cyclic subgroups by order alone.
bound = Fraction(89, 325)

@cache
def ds(t):
    return tuple(map(int, divisors(t)))

@cache
def phi(t):
    return int(totient(t))

def splitkey(kind, a, b, c):
    return (kind, *sorted((a,b,c)))

@cache
def columns(q, eps):
    s = q-eps
    T = q*q+eps*q+1
    N = q**3*(q*q-1)*(q**3-eps)
    assert gcd(3,s)==1 and gcd(s,T)==1
    W, diag, order, owner = {}, {}, {}, {}

    def add(key, d, normal):
        assert key not in W and normal % d == 0 and N % normal == 0
        diag[key] = normal//d
        order[key] = d
        W[key], r = divmod(N*phi(d), d*diag[key])
        assert r == 0

    # Linear eigenvalues lie in the scalar torus C_s, where s=q-1
    # (linear) or q+1 (unitary). Centralizers below are in SL or SU.
    def register(key, central):
        if key in owner:
            return
        kind,a,b,c = key
        d = lcm(s//gcd(s,a), s//gcd(s,b), s//gcd(s,c),
                {"s":1,"u":2,"v":4}[kind])
        gens = Counter(splitkey(kind,a*k%s,b*k%s,c*k%s)
                       for k in range(d) if gcd(k,d)==1)
        rep = min(gens)
        assert not any(t in owner for t in gens)
        owner.update((t,rep) for t in gens)
        add(rep,d,central*gens[key])
        assert W[rep] == len(gens)*(N//central)

    for a in range(s):
        for b in range(a,s):
            c = (-a-b)%s
            if c<b:
                continue
            r = len({a,b,c})
            register(("s",a,b,c), {1:N, 2:q*s*(q*q-1), 3:s*s}[r])
            if r<=2:
                register(("u",a,b,c), q**3*s if r==1 else q*s)
            if r==1:
                register(("v",a,b,c), q*q)

    # A quadratic pair determines a unique type-(2,1) torus. An
    # irreducible triple determines a unique Singer torus. Both are
    # cyclic; their Weyl normalizer factors are 2 and 3, respectively.
    for d in ds(q*q-1):
        if s%d:
            add(("B",d), d, 2*(q*q-1))
    for d in ds(T)[1:]:
        add(("C",d), d, 3*T)
    assert sum(W.values())==N
    return N,W,diag,order,owner

def audit(q, e, eps):
    assert q==2**e
    N,W,diag,order,owner = columns(q,eps)
    s,T = q-eps, q*q+eps*q+1
    rows = []
    def local(label, size, hist):
        assert sum(hist.values())==size and N%size==0 and hist.keys()<=W.keys()
        ix = N//size
        m = {}
        for c,w in W.items():
            m[c],rem = divmod(ix*hist.get(c,0),w)
            assert rem==0
        rows.append((label,ix,m))

    linear, isotropic, nonsingular = {},{},{}
    for c in W:
        kind = c[0]
        if kind=="B":
            L,U,V = 1,2,1
        elif kind=="C":
            L,U,V = 0,0,0
        else:
            distinct = len(set(c[1:]))
            if kind=="s":
                if distinct==1:
                    L,U,V = q*q+q+1, q**3+1, q*q*T
                elif distinct==2:
                    L,U,V = q+2, q+1, q*q-q+1
                else:
                    L,U,V = 3,0,3
            elif kind=="u":
                if distinct==1:
                    L,U,V = q+1,1,q*q
                else:
                    L,U,V = 2,1,1
            else:
                L,U,V = 1,1,0
        linear[c],isotropic[c],nonsingular[c] = L,U,V
    if eps==1:
        rows.extend([(f"{k}-space",q*q+q+1,linear) for k in (1,2)])
    else:
        rows.extend([("isotropic point",q**3+1,isotropic),
                     ("nonsingular point",q*q*T,nonsingular)])

    hist = Counter()
    for a in range(s):
        for b in range(s):
            hist[owner[splitkey("s",a,b,(-a-b)%s)]]+=1
        hist[owner[splitkey("u",a,a,-2*a%s)]]+=3*s
    hist["B",3]+=2*s*s
    local("frame stabilizer",6*s*s,hist)

    hist = Counter({("s",0,0,0):1,("B",3):2*T})
    for d in ds(T)[1:]:
        hist["C",d]=phi(d)
    local("Singer normalizer",3*T,hist)

    # In the linear case all prime-index subfields occur. For the
    # unitary case only odd extension degrees restrict the involution
    # to the subfield involution. Along these ranges no diagonal outer
    # extension is needed, since the subfield scalar center is trivial.
    for ell in map(int,factorint(e)):
        if eps==-1 and ell==2:
            continue
        r = 2**(e//ell)
        size,w0,_,_,_ = columns(r,eps)
        hist = Counter()
        for c,v in w0.items():
            if c[0] in ("s","u","v"):
                f = s//(r-eps)
                dest = owner[splitkey(c[0],*(f*x for x in c[1:]))]
            elif c[0]=="C" and ell==3:
                d = c[1]
                assert s%d==0
                x = s//d
                dest = owner[splitkey("s",x,(eps*r*x)%s,(r*r*x)%s)]
            else:
                dest = c
            hist[dest]+=v
        local(f"subfield q0={r}",size,hist)

    # Hartley's even-characteristic lists for these parameters: two
    # geometric point rows, triangle, Singer, and the subfields above.
    # No Hessian row (3 does not divide s), no unitary subfield in
    # the linear case (e odd), and q=2 is not used as an ambient group.
    rec = []
    for H,k,m in rows:
        assert m["s",0,0,0]==k and sum(W[c]*m[c] for c in W)==N
        omitted = tuple((c,order[c],diag[c],w) for c,w in W.items() if not m[c])
        D = sum(t[-1] for t in omitted)
        rec.append((Fraction(D,N),H,k,D))
        if 325*D<=89*N:
            print("NONPOSITIVE",q,eps,H,k,D,N,omitted,flush=True)
    name = f"{'PSL' if eps==1 else 'PSU'}3({q})"
    print(name,"cyclic classes",len(W),"unrestricted mass",sum(W.values()),
          "maximal rows",len(rows),"minimum",min(r[0] for r in rec),
          "at",[(H,k,D) for val,H,k,D in rec if val==min(r[0] for r in rec)],flush=True)
    if q<=16:
        print("  all (H,index,D,delta):",[(H,k,D,str(v)) for v,H,k,D in rec],flush=True)
    return [(v,name,H,k,D,N) for v,H,k,D in rec]

results = []
for eps,exponents in [(1,(3,5,7,9)),(-1,(2,4,6,8))]:
    for e in exponents:
        results += audit(2**e,e,eps)
print("Total maximal rows",len(results),"ties",[r for r in results if r[0]==bound],
      "violations",[r for r in results if r[0]<bound])
best = min(r[0] for r in results if r[0]>bound)
print("Smallest positive gap in this batch",best-bound,"attained at",
      [r for r in results if r[0]==best])
```
