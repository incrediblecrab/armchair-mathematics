```python
from math import comb, gcd, prod
from functools import cache
from fractions import Fraction
from collections import defaultdict
import sympy as sp

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def rising(a, k):
    return 1 if k == 0 else C(a+k-1, k)

@cache
def d(r, a, b):
    return sum((-1)**v * rising(a, r-v) * rising(b, v)
               for v in range(r+1))

# s=(y+z)^2/4, q=(y-z)^2/4, p=x-1.  With U the image of x,
# s'=s/(1-uU)^2, q'=q/(1+uU)^2, U=x+u(s'-q').
def transfer(D):
    I = [(h,j,w-h-j) for w in range(D+1)
         for h in range(w,-1,-1) for j in range(w-h+1)]
    idx = {v:i for i,v in enumerate(I)}
    E, diag = {}, {}
    for r in (1,2,5):
        cols, diag[r] = [], []
        for i,(h,j,l) in enumerate(I):
            col = {}
            z = d(r,2*j,2*l)
            diag[r].append(z)
            for t in range(min(r,D-h-j-l)+1):
                if z:
                    col[idx[h+t,j,l]] = z*C(r,t)
            # Lagrange inversion in U-x, with n added factors of s or q.
            for n in range(1,min(r,D-j-l)+1):
                for v in range(n+1):
                    J,L = 2*(j+v),2*(l+n-v)
                    A = h*d(r-n,J,L)
                    B = 2*j*d(r-n-1,J+1,L)-2*l*d(r-n-1,J,L+1)
                    for H in range(D-j-l-n+1):
                        val = ((-1)**(n-v)*C(n,v)*C(H+n-1,n-1) *
                               (A*C(r-n,H+n-h)+B*C(r-n-1,H+n-1-h)))
                        if val:
                            assert val % n == 0
                            col[idx[H,j+v,l+n-v]] = val//n
            assert col.get(i,0) == z and all(t >= i for t in col)
            cols.append(tuple(col.items()))
        E[r] = cols

    def apply(word, v, row=False):
        for r in (word[::-1] if row else word):
            if row:
                v = [sum(a*v[t] for t,a in col) for col in E[r]]
            else:
                nxt = [0]*len(I)
                for x,col in zip(v,E[r]):
                    if x:
                        for t,a in col:
                            nxt[t] += x*a
                v = nxt
        return v

    return I,idx,diag,apply

def dot(a,b):
    return sum(x*y for x,y in zip(a,b) if x and y)

def primitive(v):
    g = gcd(*v)
    return [x//g for x in v] if g > 1 else v

def power(F,v,k):
    for _ in range(k):
        v = F(v)
    return v

# A nonnegative Newton basis for a triangular period operator.
# If v_i=(T-lambda_{i-1})v_{i-1} up to positive scaling,
# T propagates the chain with nonnegative coefficients. Put a positive
# lambda first, so the initial vector keeps a strictly positive coefficient.
def chain(F, v, spectrum):
    assert min(spectrum) >= 0
    lam = sorted(spectrum)
    lam.insert(0,lam.pop(next(i for i,x in enumerate(lam) if x>0)))
    rho = max(lam)
    out = []
    for c in lam:
        v = primitive(v)
        out.append(v)
        Tv = F(v)
        if all(a == rho*b for a,b in zip(Tv,v)):
            return out
        v = [a-c*b for a,b in zip(Tv,v)]
        if not any(v):
            return out
    raise AssertionError("Cayley-Hamilton")

# Independent reconstruction in the original x,y,z monomials at k=1.
def original_slice(word, index):
    f = {(1,0,0):1}
    for r in word:
        g = defaultdict(int)
        for old,coef in f.items():
            for a in range(r+1):
                for b in range(r-a+1):
                    h = (a,b,r-a-b)
                    new = tuple(t+r-2*v for t,v in zip(old,h))
                    if min(new)<0:
                        continue
                    u,v,w = [C(t+n,n) for t,n in zip(new,h)]
                    U,V,W = [C(t+n-1,n-1) for t,n in zip(new,h)]
                    det = u*v*w-u*V*W-v*U*W-w*U*V-2*U*V*W
                    if det:
                        g[new] += coef*det
        f = g
    return [sum(c for (x,y,z),c in f.items() if x//2==index and y//2==b)
            for b in range(7)]

def experiment(D, first, second, prefix, suffix, points):
    I,idx,diag,apply = transfer(D)
    e = D-6
    v = [int(j==l==0 and h in (0,1)) for h,j,l in I]
    v = apply(prefix,v)
    A = lambda x: apply(first,x)
    B = lambda x: apply(second,x)
    Bt = lambda x: apply(second,x,True)
    spectrum = lambda word: [prod(diag[r][i] for r in word) for i in range(len(I))]
    da,db = spectrum(first),spectrum(second)
    # Homogeneity singles out the required ee exponent at x=1.
    # raw[m] extracts 4^D times the coefficient of t^m in the slice.
    raw = []
    for m in range(7):
        a = 2*m+e
        row = [sum((-1)**b*C(2*l,b)*C(2*j,a-b) for b in range(a+1))
               if h==0 and j+l==D else 0 for h,j,l in I]
        raw.append(apply(suffix,row,True))
    rows = []
    for m,t in enumerate(map(Fraction,points)):
        num,den = t.numerator,t.denominator
        rows.append([(-1)**m*sum(raw[b][i]*num**b*den**(6-b) for b in range(7))
                     for i in range(len(I))])

    print("family",prefix,first,second,suffix,"D",D,
          "states",len(I),"distinct period eigenvalues",len(set(da)),
          "largest",max(da),"separators",points,flush=True)
    X = sp.Symbol("t")
    def check(k):
        v1 = power(B,power(A,v,k),k)
        f = [dot(row,v1) for row in raw]
        assert all(c % 4**D == 0 for c in f)
        f = [c//4**D for c in f]
        assert f == f[::-1]
        gam = []
        for m in range(4):
            gam.append(f[m]-sum(gam[b]*C(6-2*b,m-b) for b in range(m)))
        if k==1:
            word = prefix+first+second+suffix
            i = sum(word)//2-6
            assert original_slice(word,i)==f
            print("k=1: ordered word",word,"index",i,"slice",f,
                  "gamma",gam,"gamma discriminant",
                  sp.discriminant(sum(c*X**b for b,c in enumerate(gam)),X),flush=True)
        if not any(f):
            return "zero"
        P = sp.Poly.from_list(f[::-1],X)
        nr = sum(m for _,m in P.intervals())
        if nr < P.degree():
            print("COUNTEREXAMPLE k",k,"gamma",gam,"degree",P.degree(),
                  "real roots with multiplicities",nr,flush=True)
            return "failure"
        return (P.degree(),nr)

    print("k=1 exact root count",check(1),flush=True)
    # For B^k A^k, test all pairings of the left and right Newton chains.
    # This proves the signs even for independently varying powers >= K.
    # For a single repeated period only the right chain is needed.
    for K in (1,2,4,8,16,32,64):
        right = chain(A,power(A,v,K),da)
        stats = []
        for row in rows:
            left = chain(Bt,power(Bt,row,K),db) if second else [row]
            signs = [dot(q,p) for q in left for p in right]
            stats.append((len(left),len(right),sum(s<0 for s in signs),
                          sum(s==0 for s in signs),signs[0]>0))
        print("K",K,"(left jets,right jets,negative,zero,anchor positive)",stats,flush=True)
        if all(neg==0 and pos for _,_,neg,zero,pos in stats):
            counts = defaultdict(int)
            for k in range(1,K):
                result = check(k) if k!=1 else check(1)
                counts[result] += 1
                if result=="failure":
                    return
            print("CERTIFIED tail k >=",K,"finite prefix",dict(counts),flush=True)
            return
    print("no certified cutoff through 64",flush=True)

experiment(7,(2,5,5,2),(),(1,),(2,),("0","-1/8","-1/2","-1"))
experiment(6,(2,5,1),(1,5,2),(),(),("0","-1/16","-1/3","-1"))
```
