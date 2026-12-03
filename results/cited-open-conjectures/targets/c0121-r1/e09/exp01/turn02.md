```python
from math import gcd
from fractions import Fraction
from functools import reduce
from itertools import groupby
import sympy as sp

A,B,C,F,e = xs = sp.symbols("A B C F e")
# Set D=1 and strip each occurrence of S=(1+D), replacing S by 1.
# At fixed F exponent f there are exactly s+v+w-f factors S.
N = (A*C+(B+e)*(1+e), F*(1+e)+C, A*F*e+A*C+B+e,
     A+B+e, C*(A+e)+B*(1+e))
rad=64
def enc(v):
    k=0
    for i in v:
        k=k*rad+i
    return k
def dec(k):
    z=[]
    for _ in xs:
        k,i=divmod(k,rad)
        z.append(i)
    assert not k
    return tuple(reversed(z))
fac=[[(enc(m),int(c)) for m,c in sp.Poly(n,*xs).terms()] for n in N]
def mul(P,F):
    Q={}
    for h,c in F:
        for k,b in P.items():
            j=k+h
            Q[j]=Q.get(j,0)+b*c
    return Q

def screen(deg,nvar,require_extra):
    counts=[0,0,0,0]   # monomials, projected rows, triples, ULC failures
    best=None
    no_ulc=None
    no_rr=None
    tested=set()
    max_rem=0
    def visit(P,ns,first,left):
        nonlocal best,no_ulc,no_rr,max_rem
        if not require_extra or any(ns[3:]):
            counts[0]+=1
            for key,group in groupby(sorted(P),key=lambda k:k//rad):
                ids=list(group)
                vs=[P[k] for k in ids]
                n=len(ids)-1
                counts[1]+=1
                if ids[-1]-ids[0]!=n:
                    raise RuntimeError(("projected gap",ns,dec(ids[0]),list(zip(ids,vs))))
                if n<2:
                    continue
                counts[2]+=n-1
                for j in range(1,n):
                    l,m,r=vs[j-1:j+2]
                    num,den=m*m,l*r
                    if best is None or num*best[1]<den*best[0]:
                        best=(num,den,ns,dec(ids[0]),vs,j)
                    if num<den:
                        raise RuntimeError(("projected deficit; restore large s",best))
                    if num*j*(n-j)<den*(j+1)*(n-j+1):
                        counts[3]+=1
                        if no_ulc is None:
                            no_ulc=(ns,dec(ids[0]),vs,j)
                # Divide out powers of 1+e before exact Sturm tests.
                if no_rr is None:
                    v=vs
                    while len(v)>1 and sum(v[::2])==sum(v[1::2]):
                        t=[v[0]]
                        for b in v[1:-1]:
                            t.append(b-t[-1])
                        assert t[-1]==v[-1]
                        v=t
                    max_rem=max(max_rem,len(v)-1)
                    if len(v)>2:
                        g=reduce(gcd,v)
                        v=tuple(i//g for i in v)
                        v=min(v,v[::-1])
                        if v not in tested:
                            tested.add(v)
                            if len(v)==3:
                                ok=v[1]**2>=4*v[0]*v[2]
                            else:
                                p=sp.Poly.from_list(v,e)
                                ok=all(p0.count_roots(-sp.oo,sp.oo)==p0.degree()
                                       for p0,_ in p.sqf_list()[1])
                            if not ok:
                                no_rr=(ns,dec(ids[0]),vs,v)
        if left:
            for j in range(first,nvar):
                ex=list(ns);ex[j]+=1
                visit(mul(P,fac[j]),tuple(ex),j,left-1)
    visit({0:1},(0,)*5,0,deg)
    print("screen",nvar,deg,"counts",counts,"minimum",Fraction(*best[:2]),best[2:],
          "first non-ULC",no_ulc,"first non-real-rooted",no_rr,
          "distinct Sturm/discriminant tests",len(tested),"max stripped degree examined",max_rem,flush=True)

# For fixed A,B,C,F exponents a,b,c,f, stripping S leaves a homogeneous
# polynomial in D,E of degree T=2*(u+w+h)+t+v-a-b-c (h is the 35 power).
# Thus projected row H_q restores as H_q*binom(s+v+w-f,d+q-T)
# for EVERY 07 power s and numerator D exponent d.
screen(14,3,False)
screen(8,5,True)
```
