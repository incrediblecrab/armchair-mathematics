```python
from collections import Counter
from itertools import product
from functools import cache
import sympy as S

# In four variables, rectangle complementation replaces (L+1,L,L-1,1)
# by (L,2,1). At (1,q,z,qz) the prefactor is (q*z)^(L-1), L=r+2.
# Thus only the fixed z-degrees 1,2,3 are needed, for every L.
def terms(L):
    top = (L,2,1)
    def hook(v,i,j):
        a = v[i]-1-j
        l = sum(w>j for w in v[i+1:])
        return 2*a+l+1, 2*a+l+2
    def strip(v,h):
        p = h + (0,)*(len(v)-len(h))
        cols = {j for u,w in zip(p,v) for j in range(u,w)}
        f = Counter()
        for i,(u,w) in enumerate(zip(p,v)):
            if u==w: continue
            for j in range(u):
                if j not in cols:
                    a,b = hook(h,i,j)
                    c,d = hook(v,i,j)
                    f.update((a,d)); f.subtract((b,c))
        return f
    def subs(v,m):
        for rows in product(*(range(max(lo,hi-3),hi+1)
                              for lo,hi in zip(v[1:]+(0,),v))):
            h = tuple(i for i in rows if i)
            if len(h)<=m and sum(top)-sum(h)<=3:
                yield h
    out=[]
    for v in subs(top,3):
        for h in subs(v,2):
            b=sum(top)-sum(h)
            if b not in (1,2,3): continue
            s=h[1] if len(h)>1 else 0
            shift=sum(top)-sum(v)+s
            f=strip(top,v)
            f.update(strip(v,h))
            # Divide P_h(1,q) by E_{L-2}, E_m=(q^2;q^2)_m/(q;q^2)_m.
            m=h[0]-s
            for j in range(min(m,L-2)+1,max(m,L-2)+1):
                sign=1 if m>L-2 else -1
                f[2*j]+=sign; f[2*j-1]-=sign
            assert sum(f.values())==0
            out.append((b,shift,{((1,e-2*L+10) if e>L else (0,e)):c
                                 for e,c in f.items() if c}))
    return out

T = terms(25)
assert T==terms(26)==terms(40)
q,Y=S.symbols('q Y')
for a in (2,3):
    W=[(1 if b==a else -1,s,f) for b,s,f in T if b in (a-1,a)]
    keys=sorted(set().union(*(set(f) for _,_,f in W)))
    common={e:min(f.get(e,0) for _,_,f in W) for e in keys}
    tot=S.Poly(0,q,Y)
    for sign,shift,f in W:
        p=S.Poly(sign*q**shift,q,Y)
        for e in keys:
            k=f.get(e,0)-common[e]
            if k:
                i,j=e
                p*=S.Poly(1-Y**i*q**j,q,Y)**k
        tot+=p
    print("a residual",a,"paths",len(W),"common (1-Y^i*q^j)^c",
          {e:v for e,v in common.items() if v},flush=True)
    fac=S.factor_list(tot.as_expr())
    print("constant",fac[0],flush=True)
    for pol,mul in fac[1]:
        P=S.Poly(pol,q,Y)
        print(" factor",mul,"degrees",P.degree_list(),"terms",len(P.terms()),
              pol if len(P.terms())<=100 else
              [(j,S.factor(P.as_expr().coeff(Y,j))) for j in range(P.degree(Y)+1)],
              flush=True)
```


