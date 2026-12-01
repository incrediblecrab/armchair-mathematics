```python
from math import comb, factorial, gcd
from functools import cache, reduce
from fractions import Fraction as Fr
from collections import Counter, deque
import sympy as sp
import numpy as np
import time

# Test the whole open exponent sector u>v>0, not just integer sample rays.
# The barycentric coordinates (A,B,C) are proportional to (u-v,v,1).
# The weight of a site (j,p,z,d) before rescaling t is p*A+(p+z)*B+d*C.
bits=(18**(5*17+18)*2**(3*17)).bit_length()+3
Q=1<<bits

@cache
def G(i,j):
    return 1 if j in (0,i) else G(i-1,j-1)+Q**j*G(i-1,j)
@cache
def J(d):
    return tuple((-1)**k*comb(d-k,k) for k in range(d//2+1))
def add(f,g,m):
    for j,b in enumerate(g):
        f[j]+=m*b
def gap(f,g,d,top,m):
    if not d%2:
        m=-m
    for i,b in enumerate(J(d-int(top))):
        for j,c in enumerate(g):
            f[i+j]+=m*b*c
@cache
def mix(i,b):
    if i+b==0:
        return (1,)
    rows=[[0]*(k//2+1) for k in range(i+b)]
    for j in range(i+1):
        for z in range(b+1-(j==i)):
            add(rows[j+z],mix(j,z),G(i,j)*comb(b,z))
    f=[0]*((i+b)//2+1)
    for k,row in enumerate(rows):
        gap(f,row,i+b-k,False,1)
    return tuple(f)

def sites(a,s,h):
    r=a+s+h
    @cache
    def core(R,top,b,I):
        f=[0]*((R-int(top))//2+1)
        for i in range(I+1):
            gap(f,mix(i,b),R-i-b,top,G(a,i))
        return f
    def base(R,top,p,z):
        I=a if p<s and z<h else a-1-max(p-s,0)-max(z-h,0)
        return core(R,top,p+z,I)
    def side(K,L,swap):
        rows=[]
        for l in range(L):
            R=a+K+l
            row=[]
            for p in range(K+a):
                f=[0]*(R//2+1)
                for k in range(l+1):
                    P,Z=(k,p) if swap else (p,k)
                    add(f,base(R,False,P,Z),comb(l,k))
                for k in range(l):
                    gap(f,rows[k][p],l-k,False,comb(l,k))
                row.append(f)
            rows.append(row)
        return rows
    S,T=side(s,h,False),side(h,s,True)
    rows=[[] for j in range((r-1)//2+1)]
    for p in range(s+a):
        for z in range(h+a):
            f=list(base(r,True,p,z))
            if z<h:
                gap(f,S[z][p],h-z,True,1)
            if p<s:
                gap(f,T[p][z],s-p,True,1)
            for j,b in enumerate(f):
                if not b:
                    continue
                x=abs(b)
                d=x.bit_length()//bits
                unit=Q**d
                lc=(2*x+unit)//(2*unit)
                assert lc and 2*abs(x-lc*unit)<unit
                rows[j].append((j,p,p+z,d,Fr(lc if b>0 else -lc,
                                             factorial(p)*factorial(z))))
    return [[v for v in row if not any(w!=v and all(w[i]>=v[i] for i in (1,2,3))
                                        for w in row)] for row in rows]

def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def norm(P):
    g=reduce(gcd,P)
    return tuple(x//g for x in P)
def middle(P,R):
    return norm(tuple(x+y for x,y in zip(P,R)))
triangle=[(1,0,0),(0,1,0),(0,0,1)]
def clip(poly,L):
    out=[]
    prev=poly[-1]
    a=dot(prev,L)
    for cur in poly:
        b=dot(cur,L)
        if a*b<0:
            out.append(norm(tuple(abs(b)*x+abs(a)*y for x,y in zip(prev,cur))))
        if b>=0:
            out.append(cur)
        prev,a=cur,b
    return out
def area(poly):
    return abs(sum(Fr(P[0]*R[1]-P[1]*R[0],sum(P)*sum(R))
                   for P,R in zip(poly,poly[1:]+poly[:1])))
def prim(f):
    b=reduce(gcd,f)
    return tuple(z//b for z in f)

t=sp.Symbol("t")
@cache
def sturm(f):
    P=sp.Poly.from_list(f[::-1],gens=t,domain=sp.ZZ)
    S=P.sqf_part()
    neg=int(S.count_roots(-sp.oo,0))
    real=neg if min(f)>=0 and f[0]>0 else int(S.count_roots(-sp.oo,sp.oo))
    return P.degree(),S.degree(),neg,real

# For a limit sum c^p e^z f_pz(t), seek common rational sign separators.
# Floating-point roots only propose test points; successful signs are exact.
@cache
def common(polys):
    n=len(polys[0])-1
    if not (min(f[0] for f in polys)>=0 and max(f[0] for f in polys)>0 and
            min(f[-1] for f in polys)>=0 and max(f[-1] for f in polys)>0):
        return False
    if len(polys)==1:
        return sturm(polys[0])==(n,n,n,n)
    if n==1:
        return True
    knots={0.}
    for f in polys:
        ff=np.trim_zeros(np.array(f[::-1],dtype=float),'f')
        for z in np.roots(ff):
            if abs(z.imag)<1e-6*max(1,abs(z.real)) and z.real<0:
                knots.add(-float(z.real))
    knots=sorted(knots)
    knots.append(2*knots[-1]+1)
    count=0
    for l,r in zip(knots,knots[1:]):
        if r-l<1e-13*max(1,r):
            continue
        x=Fr(-(l+r)/2).limit_denominator(10**9)
        mon=[x.numerator**j*x.denominator**(n-j) for j in range(n+1)]
        vals=[(-1)**(count+1)*sum(y*z for y,z in zip(f,mon)) for f in polys]
        if min(vals)>=0 and max(vals)>0:
            count+=1
            if count==n-1:
                return True
    return False

def record(active):
    lo=min(v[0] for v in active)
    hi=max(v[0] for v in active)
    p0=min(v[1] for v in active)
    z0=min(v[2]-v[1] for v in active)
    den=reduce(sp.ilcm,(v[-1].denominator for v in active),1)
    D={}
    for j,p,pz,d,b in active:
        D.setdefault((p-p0,pz-p-z0),[0]*(hi-lo+1))[j-lo]+=int(den*b)
    g=reduce(gcd,(x for f in D.values() for x in f))
    return tuple(sorted((p,z,tuple(v//g for v in f)) for (p,z),f in D.items()))

bad_example=None
def explore(a,s,h):
    global bad_example
    rows=sites(a,s,h)
    allv=[v for row in rows for v in row]
    n=len(rows)-1
    mx=max(max(v[1:4]) for v in allv)
    pending=deque()
    seen=set()
    def probe(P,D):
        # Lexicographic infinitesimal: P + eps*D, then generic tie breaks.
        b=16*(n+1)*(mx+1)*(1+sum(abs(x) for x in D))
        X=tuple((P[k]*b+D[k])*b**3+b**(2-k) for k in range(3))
        hull=[]
        for j,row in enumerate(rows):
            w,v=max((dot(X,v[1:4]),v) for v in row)
            while len(hull)>1:
                i,z,_=hull[-2]
                k,y,_=hull[-1]
                if (y-z)*(j-k)>(w-y)*(k-i):
                    break
                hull.pop()
            hull.append((j,w,v))
        for left,right in zip(hull,hull[1:]):
            pair=(left[2],right[2])
            if pair not in seen:
                seen.add(pair)
                pending.append(pair)
    probe((1,1,1),(0,0,0))
    areas=[Fr(0)]*n
    samples={}
    while pending:
        f,g=pending.popleft()
        i,k=f[0],g[0]
        inequalities=[]
        poly=list(triangle)
        for v in allv:
            j=v[0]
            L=tuple((k-j)*f[b]+(j-i)*g[b]-(k-i)*v[b] for b in (1,2,3))
            inequalities.append(L)
            if min(L)<0:
                # The generic probe puts this pair in a positive-area cell.
                poly=clip(poly,L)
                assert len(poly)>=3
        ar=area(poly)
        assert ar>0
        for j in range(i,k):
            areas[j]+=ar
        center=norm(tuple(map(sum,zip(*poly))))
        pts={center}
        for P,R in zip(poly,poly[1:]+poly[:1]):
            if min(P)>0:
                pts.add(P)
            M=middle(P,R)
            if min(M)>0:
                pts.add(M)
                probe(M,tuple(-v for v in center))
        for P in pts:
            act=tuple(v for v,L in zip(allv,inequalities) if dot(P,L)==0)
            if act not in samples:
                lam=Fr(dot(P,f[1:4])-dot(P,g[1:4]),(k-i)*P[2])
                samples[act]=(P,lam)
    assert areas==[1]*n, (a,s,h,areas)
    passed=failed=0
    for act,(P,lam) in samples.items():
        rec=record(act)
        polys=tuple(sorted(set(prim(f) for p,z,f in rec)))
        if common(polys):
            passed+=1
        else:
            failed+=1
            if bad_example is None:
                bad_example=((a,s,h),P,lam,rec)
                print("first without common certificate",bad_example,flush=True)
            for c,e in [(1,1),(1,8),(8,1),(1,100),(100,1),(2,3),(3,2)]:
                f=prim(tuple(sum(c**p*e**z*v[j] for p,z,v in rec)
                             for j in range(len(polys[0]))))
                if f[0]==0 or f[-1]==0:
                    print("endpoint cancellation",a,s,h,P,lam,c,e,f,flush=True)
                    continue
                cert=sturm(f)
                if cert[1]!=cert[3]:
                    print("NONREAL LIMIT",a,s,h,"u,v",Fr(P[0]+P[1],P[2]),Fr(P[1],P[2]),
                          "lambda",lam,"c,e",c,e,"ascending face",f,cert,flush=True)
                    raise SystemExit
    return len(seen),len(samples),passed,failed

# Cover both block orientations by taking ordered rank splits. Work in
# cyclic rank order, starting with the largest left geometries.
ranks=[17,9,16,10,15,11,14,12,13]
patterns=[(r-s-h,s,h) for b in range(2,17) for r in ranks for s in range(1,b)
          for h in [b-s] if r-b>=1]
start=time.monotonic()
tot=Counter()
rank_counts=Counter()
for idx,(a,s,h) in enumerate(patterns,1):
    stats=explore(a,s,h)
    tot.update(dict(zip(("open cells","active sets","universal signs","uncertified"),stats)))
    rank_counts[a+s+h]+=1
    if idx==1 or idx%50==0:
        print("patterns",idx,"last",(a,s,h),stats,"total",dict(tot),
              "seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>235:
        break
print("sector u>v>0 complete for",idx,"of",len(patterns),"ordered patterns",
      sorted(rank_counts.items()),dict(tot),"unique sign systems",common.cache_info(),
      "last",(a,s,h),flush=True)
```
