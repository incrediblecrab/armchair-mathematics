```python
from math import comb, factorial, gcd
from sympy import Poly, symbols

def gaussian_table(R, p):
    G = [[0]*(R+1) for _ in range(R+1)]
    powers = [p**j for j in range(R+1)]
    for n in range(R+1):
        G[n][0] = 1
        for j in range(1,n+1):
            G[n][j] = G[n-1][j] + powers[n-j]*G[n-1][j-1]
    return G

def gamma(h):
    n = len(h)-1
    v = []
    for i in range(n//2+1):
        v.append(h[i]-sum(c*comb(n-2*j,i-j) for j,c in enumerate(v)))
    return v

def pencil_endpoints(R, p):
    G = gaussian_table(R,p)
    full = [[1]]
    for n in range(1,R+1):
        pg, lo, hi = [[0]*(n+1) for _ in range(3)]
        for v in (pg,lo,hi):
            v[n] = (-1)**n
        for j in range(1,n+1):
            h = full[n-j]
            top, hyp = G[n][j], G[n-1][j]
            core = G[n-2][j] if n >= 2 else 0
            counts = [top, top-hyp, top-(p-1)*hyp+(p-2)*core]
            s = 0
            for k in range(min(n+1,len(h)+j)):
                if k < len(h):
                    s += h[k]
                if k > j:
                    s -= h[k-j-1]
                w = (-1)**(j+1)*s
                pg[k] += counts[0]*w
                lo[k] += counts[1]*w
                hi[k] += counts[2]*w
        assert pg[-1] == 0
        full.append(pg[:-1])
        if n >= 6:
            assert all(v[-1]==0 and v[:-1]==v[-2::-1] for v in (lo,hi))
            yield n, gamma(lo[:-1]), gamma(hi[:-1])

def sign(x):
    return int(x>0)-int(x<0)

def variations(B):
    s = [sign(x) for x in B if x]
    return sum(a!=b for a,b in zip(s,s[1:]))

def split(B):
    n = len(B)-1
    L,R = [],[]
    for k in range(n+1):
        L.append(B[0] << (n-k))
        R.append(B[-1] << (n-k))
        B = [a+b for a,b in zip(B,B[1:])]
    return L,R[::-1]

def simultaneous(g,h,p):
    # Bernstein coefficients of (1-u)^m gamma(-p*u/(1-u)), up to positive scale.
    m = len(g)-1
    def bern(v):
        c = gcd(*v)
        return [(x//c)*(-p)**j*factorial(j)*factorial(m-j)
                for j,x in enumerate(v)]
    signs = []
    def add(x,y):
        if x and y and (x>0)==(y>0):
            s = sign(x)
            if not signs or signs[-1]!=s:
                signs.append(s)
    def visit(A,B,depth):
        va,vb = variations(A),variations(B)
        add(A[0],B[0])
        if va==vb==0:
            # On the open interval each polynomial has its nonzero coefficient sign.
            add(next(v for v in A if v), next(v for v in B if v))
        elif depth<30 and not (
            all((A[0],A[-1],B[0],B[-1])) and
            (va+vb==1 or (va==vb==1 and sign(A[0])==sign(B[0])))
        ):
            L,R = split(A)
            S,T = split(B)
            visit(L,S,depth+1)
            visit(R,T,depth+1)
        add(A[-1],B[-1])
    visit(bern(g),bern(h),0)
    # m sign changes at ordered common-sign witnesses certify m negative
    # roots for EVERY nonnegative combination, including all integer deletions.
    return len(signs)-1

x = symbols("x")
def exact_failure(v):
    P = Poly.from_list(v[::-1],x)
    neg = sum(mult for _,mult in P.intervals(inf=None,sup=0))
    return neg != P.degree(), neg

primes = [2,3,5,7,11,17,31,61,127,251,1009,10007,65537]
R = 48
failures = []
for p in primes:
    ok, missing = [],[]
    for r,g,h in pencil_endpoints(R,p):
        assert min(g+h)>0
        got = simultaneous(g,h,p)
        if got == (r-1)//2:
            ok.append(r)
        else:
            missing.append((r,got))
            ds = (range(1,p) if p<=31 else
                  sorted({1,2,p//8,p//4,p//2,3*p//4,7*p//8,p-2,p-1}))
            for d in ds:
                if p==2:
                    v=g
                else:
                    v=[((p-1-d)*a+(d-1)*b)//(p-2) for a,b in zip(g,h)]
                bad,nneg = exact_failure(v)
                if bad:
                    print("COUNTEREXAMPLE pencil r,p,d",r,p,d,"gamma ascending",v,
                          "negative real roots with multiplicity",nneg,flush=True)
                    raise SystemExit
    failures += [(p,row) for row in missing]
    print("p",p,"certified ranks",len(ok),"of",R-5,"missing",missing[:12],flush=True)

print("simultaneously certified rank/prime pairs",len(primes)*(R-5)-len(failures),
      "missing",len(failures),
      "integer triples certified by common separators",
      sum((R-5)*(p-1) for p in primes)-sum(p-1 for p,_ in failures))
```
