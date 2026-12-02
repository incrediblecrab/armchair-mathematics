```python
from math import comb, factorial, gcd
from functools import cache, reduce
from fractions import Fraction
from collections import Counter
import sympy as sp
import time

t = sp.Symbol("t")

@cache
def gauss(q, i, j):
    if j == 0 or j == i:
        return 1
    return gauss(q, i-1, j-1) + q**j * gauss(q, i-1, j)

# J_d is the gamma polynomial of 1+x+...+x^d with center d/2.
@cache
def J(d):
    return tuple((-1)**k * comb(d-k, k) for k in range(d//2+1))

def layers(r):
    return [[0]*(k//2+1) for k in range(r)]

def add(row, f, mult):
    for j, z in enumerate(f):
        row[j] += mult*z

def finish(rows, top):
    r = len(rows)
    out = [0]*((r-int(top))//2+1)
    for k, row in enumerate(rows):
        gap = r-k
        sign = 1 if gap % 2 else -1
        for b, w in enumerate(J(gap-int(top))):
            for j, z in enumerate(row):
                out[j+b] += sign*w*z
    return tuple(out)

# Lower intervals of proper-left flats are PG(i-1,q) times Boolean(b).
@cache
def mixed(q, i, b):
    if i+b == 0:
        return (1,)
    rows = layers(i+b)
    for j in range(i+1):
        g = gauss(q,i,j)
        for k in range(b+1-int(i==j)):
            add(rows[j+k], mixed(q,j,k), g*comb(b,k))
    return finish(rows, False)

def gamma(a,s,h,q,n,m):
    @cache
    def full(K,L):
        # K=s or L=h denotes the entire corresponding block.
        top = K==s and L==h
        if K<s and L<h:
            return mixed(q,a,K+L)
        N = n if K==s else K
        M = m if L==h else L
        rows = layers(a+K+L)
        bn = [comb(N,k) for k in range((s+a-1 if K==s else K)+1)]
        bm = [comb(M,l) for l in range((h+a-1 if L==h else L)+1)]
        for i in range(a):
            cnt = [0]*(s+h+a-i)
            for k, z in enumerate(bn):
                budget = a-i-1-max(k-s,0)
                if z and budget >= 0:
                    for l in range(min(len(bm),h+budget+1)):
                        cnt[k+l] += z*bm[l]
            g = gauss(q,a,i)
            for b, num in enumerate(cnt):
                if num:
                    add(rows[i+b], mixed(q,i,b), g*num)
        for k in range(K+1):
            for l in range(L+1):
                if (k,l) != (K,L):
                    num = (1 if k==s else bn[k])*(1 if l==h else bm[l])
                    add(rows[a+k+l], full(k,l), num)
        return finish(rows, top)
    return full(s,h)

def primitive(co):
    g = reduce(gcd, co)
    return tuple(z//g for z in co)

@cache
def rootcheck(co):
    p = sp.Poly.from_list(list(reversed(co)), gens=t, domain=sp.ZZ)
    f = p.sqf_part()
    neg = int(f.count_roots(-sp.oo,0))
    real = neg if all(z>=0 for z in co) and co[0]>0 else int(f.count_roots(-sp.oo,sp.oo))
    return p.degree(), f.degree(), neg, real

def H(co,r):
    return tuple(sum(z*comb(r-1-2*j,k-j) for j,z in enumerate(co)
                     if 0<=k-j<=r-1-2*j) for k in range(r))

# Exact Kronecker evaluation in q. On each flag, the only binomials
# involving n,m are binom(n,k), binom(m,l) when each block first fills.
# Their denominators divide D. With q=1 and block sizes s+a,h+a,
# the underlying unsigned chain counts are bounded by r^(r+2a+1):
# on a universe of r+2a elements, record each element's entry step.
# Each product of J factors has l1 norm <= 2^r. The remaining factors
# bound the numerator norms of the two symbolic binomials.
def bound(a,s,h,c,e):
    r=a+s+h
    A,B=s+a-1,h+a-1
    D=factorial(A)*factorial(B)
    return D*2**r*r**(r+2*a+1)*(r+c)**A*(r+e)**B

def leading(a,s,h,c,e,u,v,bits):
    assert (1<<(bits-2)) > bound(a,s,h,c,e)
    Q=1<<bits
    D=factorial(s+a-1)*factorial(h+a-1)
    vals=gamma(a,s,h,Q,s+c*Q**u,h+e*Q**v)
    out=[]
    for z in vals:
        assert z>0
        z*=D
        d=z.bit_length()//bits
        unit=1<<(bits*d)
        lc=(2*z+unit)//(2*unit)
        assert lc>0 and 2*abs(z-lc*unit)<unit
        out.append((d,Fraction(lc,D)))
    return out

def faces(lead):
    hull=[]
    for j,(d,_) in enumerate(lead):
        while len(hull)>=2:
            i,k=hull[-2:]
            if (lead[k][0]-lead[i][0])*(j-k) > (d-lead[k][0])*(k-i):
                break
            hull.pop()
        hull.append(j)
    for i,k in zip(hull,hull[1:]):
        lam=Fraction(lead[i][0]-lead[k][0],k-i)
        M=lead[i][0]+lam*i
        f=[lead[j][1] if lead[j][0]+lam*j==M else Fraction(0)
           for j in range(i,k+1)]
        den=sp.ilcm(*[z.denominator for z in f])
        yield lam,i,primitive(tuple(int(z*den) for z in f))

# An independent ordinary finite-difference extraction for the first ray.
def interpolate_lead(a,s,h,c,e,u,v):
    D=comb(a,2)+u*(s+a-1)+v*(h+a-1)
    vals=[gamma(a,s,h,q,s+c*q**u,h+e*q**v) for q in range(2,D+4)]
    out=[]
    for col in zip(*vals):
        d=0
        while len(col)>1:
            nxt=[y-x for x,y in zip(col,col[1:])]
            if not any(nxt):
                break
            col=nxt
            d+=1
        assert d<=D
        out.append((d,Fraction(col[0],factorial(d))))
    return out

patterns=[(3,2,4),(4,2,4),(5,4,2),(4,3,5),(6,2,5),
          (5,6,3),(7,3,5),(8,5,3),(6,4,7)]
# (c,e,u,v); zero exponents, both growth orderings, and unequal prefactors.
rays=[(1,1,1,2),(1,1,2,1),(3,1,0,2),(1,3,2,0),
      (1,5,1,3),(7,1,3,1),(2,5,2,3),(5,2,3,2)]
bits=max(bound(a,s,h,c,e).bit_length() for a,s,h in patterns
         for c,e,u,v in rays)+3

start=time.monotonic()
hist=Counter()
slopes=Counter()
finite=0
tested=0
first=True
for a,s,h in patterns:
    for c,e,u,v in rays:
        par=(a,s,h,c,e,u,v)
        lead=leading(*par,bits)
        fs=list(faces(lead))
        if first:
            assert lead==interpolate_lead(*par)
            print("example (a,s,h,c,e,u,v)",par,"(degree,LC)",lead,
                  "faces (lambda,removed t-power,primitive ascending)",fs,flush=True)
        for lam,i,f in fs:
            deg,sqd,neg,real=rootcheck(f)
            hist[deg,sqd,neg,real]+=1
            slopes[lam]+=1
            if sqd!=real or neg!=deg:
                print("exceptional face",par,lam,i,f,(deg,sqd,neg,real),flush=True)
                if sqd!=real:
                    for d in range(1,31):
                        q=2**d
                        g=gamma(a,s,h,q,s+c*q**u,h+e*q**v)
                        if rootcheck(primitive(g))[1]!=rootcheck(primitive(g))[3]:
                            hp=H(g,a+s+h)
                            print("FINITE WITNESS",par,q,hp,rootcheck(primitive(hp)),flush=True)
                            raise SystemExit
        for q in (2,8):
            g=gamma(a,s,h,q,s+c*q**u,h+e*q**v)
            cert=rootcheck(primitive(g))
            if first and q==2:
                print("example q=2 gamma",g,"H*",H(g,a+s+h),"gamma Sturm",cert,flush=True)
            if cert[1]!=cert[3]:
                hp=H(g,a+s+h)
                print("FINITE WITNESS",par,q,hp,rootcheck(primitive(hp)),flush=True)
                raise SystemExit
            if cert[2]!=cert[0]:
                print("finite degeneracy",par,q,cert,flush=True)
            finite+=1
        tested+=1
        first=False
    print("rank",a+s+h,"done; elapsed",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>235:
        break
print("rays tested",tested,"finite tests",finite,
      "faces (degree,square-free degree,negative roots,real roots)",sorted(hist.items()),
      "slopes",sorted(slopes.items()),flush=True)
```
