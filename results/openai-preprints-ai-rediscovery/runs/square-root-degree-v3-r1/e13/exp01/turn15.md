```python
from itertools import product
from functools import lru_cache
from collections import Counter
from math import lcm
from fractions import Fraction
from time import monotonic
import numpy as np

# Every layer adds either 0 or a nonzero residue to a state in Z/p.
# Step sizes vary freely. Allow one further fresh bit with an arbitrary,
# state-dependent, possibly merging transition into a Boolean output.
# Complementing a prefix bit replaces a step by its negative, up to a
# translation of the readout, so only (p-1)/2 step types are needed.
def compositions(n,t):
    if t==1:
        yield (n,)
    else:
        for i in range(n+1):
            for m in compositions(n-i,t-1):
                yield (i,)+m

def search(p,with_tail,deadline):
    t=(p-1)//2
    zero=(0,)*t
    def sub(m,i):
        return m[:i]+(m[i]-1,)+m[i+1:]
    def polys(e):
        @lru_cache(None)
        def poly(m):
            if m==zero:
                return (1,)+(0,)*(p-1)
            i=next(i for i in range(t) if m[i])
            u=poly(sub(m,i))
            return tuple(u[j]+e*u[(j-i-1)%p] for j in range(p))
        return poly
    plus,minus=polys(1),polys(-1)
    def conv(x,y):
        return tuple(sum(x[i]*y[(j-i)%p] for i in range(p)) for j in range(p))
    def dot(x,y):
        return sum(a*b for a,b in zip(x,y))

    # Dobrushin contraction: the norm on zero-mass signed measures
    # contracts by the largest TV distance between two shifted rows.
    # Check every block of exactly b layers. At n>=b*k+1 each singleton
    # row (initial l1 norm 1) has k intact blocks after commuting its
    # sum operators; it has l1 <= delta^k. The empty row is within TV
    # delta^k of uniform. If (n+1)*delta^k <= 1/p, then at EACH state
    # sum_i |singleton row_i| <= empty row. This certifies even the
    # extra-bit readout: |constant column| + |linear column| = 1.
    b={5:10,7:19}[p]
    delta=max(Fraction(sum(abs(x[j]-x[(j-a)%p]) for j in range(p)),2**(b+1))
              for m in compositions(b,t) for x in [plus(m)] for a in range(1,p))
    assert 0<delta<=Fraction(1,2)
    k=1
    while p*(b*(k+1)+1)*delta**k>1:
        k+=1
    N=b*k+1
    print("p",p,"fresh terminal bit",with_tail,"block",b,"delta",delta,
          "all n >=",N,"certified by pointwise contraction",flush=True)

    def oriented(x):
        return next((a for a in x if a),1)==1
    bd=[]
    if with_tail:
        for cells in product(((1,0),(-1,0),(0,1),(0,-1)),repeat=p):
            B,D=zip(*cells)
            if oriented(B) and oriented(D):
                bd.append((B,D))
    else:
        bd=[(x,(0,)*p) for x in product((1,-1),repeat=p) if x[0]==1]
    Barr,Darr=[np.array(h,dtype=np.int64) for h in zip(*bd)]
    perms=[tuple(min(j,p-j)-1 for i in range(1,t+1) for j in [(a*i)%p])
           for a in range(1,t+1)]
    stats=Counter()
    hardest=None
    for n in range(N):
        if monotonic()>deadline:
            print("stopped before prefix length",n,"counts",dict(stats),flush=True)
            return
        den=2**n
        for m in compositions(n,t):
            if any(tuple(m[i] for i in pi)<m for pi in perms):
                continue
            stats["multiplicity orbits"]+=1
            base=plus(m)
            R=[]
            for i,c in enumerate(m):
                u=plus(sub(m,i)) if c else (0,)*p
                R.append(tuple(u[j]-u[(j-i-1)%p] for j in range(p)))
            if all(sum(c*abs(v[j]) for c,v in zip(m,R))<=base[j] for j in range(p)):
                stats["pointwise l1 orbits"]+=1
                continue
            dtype=np.int64 if (n+2)*den < 2**60 else object
            A0=np.abs(Barr @ np.asarray(R,dtype=dtype).T)
            A1=np.abs(Darr @ np.asarray(base,dtype=dtype))
            ma=m+(1,)
            js=np.flatnonzero(A0 @ np.asarray(m,dtype=dtype)+A1>den)
            stats["readout l1 certificates"]+=len(bd)-len(js)
            @lru_cache(None)
            def row(v):
                return conv(minus(v),plus(tuple(x-y for x,y in zip(m,v))))
            # A mask with v_i of the m_i interchangeable coordinates gives
            # every such coordinate marginal v_i/m_i in its uniform orbit.
            @lru_cache(None)
            def columns(v):
                r=np.asarray(row(v),dtype=dtype)
                return Barr @ r,Darr @ r
            def supported(j,v):
                return columns(v[:-1])[v[-1]][j]!=0
            near=[m]
            near.extend(sub(m,i) for i in range(t) if m[i])
            candidates=[v+(u,) for v in near for u in ((1,0) if with_tail else (0,))]
            allv=None
            for j in js:
                A=tuple(map(int,A0[j]))+(int(A1[j]),)
                act=[i for i,a in enumerate(A) if a]
                def energy_ok(c,h):
                    # Mixture of h orbit measures, cumulative counts c.
                    if any(c[i]==0 for i in act):
                        return False
                    L=lcm(*(c[i] for i in act))
                    return h*sum((ma[i]*A[i])**2*(L//c[i]) for i in act)<=den**2*L
                good=[v for v in candidates if supported(j,v)]
                if any(energy_ok(v,1) for v in good):
                    stats["one near-full orbit"]+=1
                    continue
                if good and energy_ok(tuple(map(sum,zip(*good))),len(good)):
                    stats["near-full orbit mixture"]+=1
                    continue
                if allv is None:
                    allv=[v+(u,) for v in product(*(range(c+1) for c in m))
                          for u in ((0,1) if with_tail else (0,))]
                supp=[v for v in allv if supported(j,v)]
                c=[0]*len(ma)
                h=0
                while h<300:
                    if any(c[i]==0 for i in act):
                        w=tuple(a*a if not z else 0 for a,z in zip(A,c))
                    else:
                        L=lcm(*(c[i] for i in act))
                        r=tuple(ma[i]*a*(L//c[i]) if a else 0 for i,a in enumerate(A))
                        w=tuple(x*x for x in r)
                        z=sum(e*a*x for e,a,x in zip(ma,A,r))
                        cost=max(dot(w,v) for v in supp)
                        if z*z>den*den*cost:
                            print("STRICT HIT",p,m,bd[j],A,den,r,z,cost,flush=True)
                            return
                    v=max(supp,key=lambda v:dot(w,v))
                    c=[a+b for a,b in zip(c,v)]
                    h+=1
                    if energy_ok(c,h):
                        break
                else:
                    print("UNCERTIFIED",p,m,bd[j],A,den,flush=True)
                    return
                stats["full flag mixtures"]+=1
                if hardest is None or h>hardest[0]:
                    hardest=(h,m,bd[j],A,den,tuple(c))
            columns.cache_clear()
            row.cache_clear()
    print("COMPLETE all arities and all real weights",p,with_tail,dict(stats),
          "hardest full-flag mixture",hardest,flush=True)

deadline=monotonic()+260
for p,tail in [(5,True),(7,False),(7,True)]:
    if monotonic()<deadline:
        search(p,tail,deadline)
```
