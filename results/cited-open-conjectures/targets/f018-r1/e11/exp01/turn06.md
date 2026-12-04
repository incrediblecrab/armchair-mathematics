```python
from collections import Counter, defaultdict
from functools import cache, lru_cache
from math import comb, factorial
from random import Random

# Same-side midpoint test with m,n eliminated. Write a=(1+u)s/v,
# b=(1+e)s/t, K=a+b+ab. After removing X^n(ev)^(m-i), the r term is
# B_i(r)*[key] H K^r (1+a)^d below m, or ... (1+b)^d above m.
# For h=floor((r+z)/2), k=ceil((r+z)/2), the binomial prefactors obey
# B_i(h)B_i(k)/[B_{i-1}(r)B_{i+1}(z)] >= r!z!/(h!k!).
# Indeed (N-r)!/(n-r)! is log-concave in r, as is 1/(i-r)!
# jointly along the midpoint rounding (N=m+n); interchange m,n and
# i,N-i on the high side. The bound is attained in the large-power limit
# with d fixed. Thus only a univariate polynomial in d remains per pair.

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

O=(0,)*5
u,v,s,t,e=[tuple(int(i==j) for i in range(5)) for j in range(5)]
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
ev=add(e,v)
J=(s,add(s,e),t)
bases=((O,u,v),(O,e,v,ev,*(add(u,j) for j in J)),
       (v,ev,*J,*(add(u,j) for j in J)),(O,v,add(u,s),add(u,t)))
def Hpoly(hp,gmax):
    H={O:1}
    for power,base in zip(hp,bases):
        for _ in range(power):
            T=defaultdict(int)
            for x,c in H.items():
                for y in base:
                    if x[2]+y[2]<=gmax: T[add(x,y)]+=c
            H=T
    return H

def profiles(H,g):
    P=defaultdict(Counter)
    for (U,V,S,T,E),weight in H.items():
        for p in range(g-S+1):
            q=g-S-p
            for du in range(p+1):
                for de in range(q+1):
                    P[U+du,V-p,g,T-q,E+de][p,q]+=weight*C(p,du)*C(q,de)
    return P

@cache
def tab(g,p,q,r,high):
    # [a^p b^q] K^r (1+a)^d, or with a,b swapped.
    if high: p,q=q,p
    v=C(r,q)
    return tuple(v*C(q+d,p-r+q) for d in range(2*g+3)) if v and p>=r-q else ()

def certificate(values):
    # Values at d=1,...,2g+1; the degree is <=2g.
    # Return either an actual failure or the first negative forward difference.
    vals=values
    unresolved=None
    for degree in range(len(values)):
        if vals[0]<0 and unresolved is None: unresolved=(degree,vals[0])
        vals=[b-a for a,b in zip(vals,vals[1:])]
    if unresolved is None: return None
    if min(values)<0: return ("negative value",next(j+1 for j,t in enumerate(values) if t<0))
    return ("negative difference",unresolved)

shifts=((-1,-1,0,0,0,0),(-1,0,0,-1,0,-1),(0,0,-1,-1,-1,-2),
        (0,-1,0,0,-1,-1),(0,0,-1,0,-1,-1),(-1,-1,1,0,0,0))
def tcenter(P,i,load):
    I,U,V,S,T,E=[j+sum(x*h[k] for x,h in zip(P,shifts))
                  for k,j in enumerate((i,*load))]
    return U,I+V,-U-V+T,S,E-S-T,T

def run(hp,gs,limit):
    H=Hpoly(hp,max(gs))
    rng=Random(314671)
    for g in gs:
        P=profiles(H,g)
        keys=sorted({add(key,ev) for key in P}&{sub(key,ev) for key in P})
        exhaustive=len(keys)<=limit
        if not exhaustive: keys=rng.sample(keys,limit)
        fac=list(map(factorial,range(g+1)))
        for high in (False,True):
            cnt=Counter()
            first={}
            seen_values=set()
            @lru_cache(maxsize=256)
            def table(key):
                out=[]
                for r in range(g+1):
                    v0=[0]*(2*g+3)
                    for (p,q),c in P.get(key,{}).items():
                        ts=tab(g,p,q,r,high)
                        if ts: v0=[x+c*y for x,y in zip(v0,ts)]
                    out.append(tuple(v0))
                return out
            for key in keys:
                left,mid,right=map(table,(sub(key,ev),key,add(key,ev)))
                # d=i-m above, m-i below. Evaluate translated endpoints.
                o=1 if high else -1
                for r,F in enumerate(left):
                    if not F[-1]: continue
                    for z,G in enumerate(right):
                        if not G[-1]: continue
                        j,k=(r+z)//2,(r+z+1)//2
                        H0,H1=mid[j],mid[k]
                        vals=tuple(fac[r]*fac[z]*H0[d]*H1[d]-
                                   fac[j]*fac[k]*F[d-o]*G[d+o] for d in range(1,2*g+2))
                        cnt["feasible polynomial pairs"]+=1
                        if not any(vals):
                            cnt["identically zero"]+=1
                            continue
                        # Only use a bounded cache; duplicate polynomials are common.
                        if vals in seen_values: continue
                        reason=certificate(vals)
                        if not reason:
                            if len(seen_values)<50000: seen_values.add(vals)
                            continue
                        name,wh=reason
                        cnt[name]+=1
                        if name not in first:
                            first[name]=(key,r,z,wh)
                            if name=="negative value":
                                d=wh
                                for scale in (10,30,100,300,1000,3000,10000):
                                    m=scale if high else scale+d
                                    n=scale+d if high else scale
                                    i=m+d if high else m-d
                                    N=m+n
                                    # Common renormalization: divide all three by
                                    # C(N,i)/(N)_g, retaining integer numerators.
                                    from fractions import Fraction
                                    def falling(x,k):
                                        return C(x,k)*fac[k]
                                    def weights(t0):
                                        io=i+t0
                                        rel=(Fraction(i,N-i+1) if t0==-1 else
                                             Fraction(N-i,i+1) if t0==1 else Fraction(1))
                                        return [rel*C(m if high else n,jj)*
                                                falling(N-io if high else io,jj)*
                                                falling(N-jj,g-jj) for jj in range(g+1)]
                                    LL=[a*ts[d-o] for a,ts in zip(weights(-1),left)]
                                    MM=[a*ts[d] for a,ts in zip(weights(0),mid)]
                                    RR=[a*ts[d+o] for a,ts in zip(weights(1),right)]
                                    if MM[j]*MM[k]>=LL[r]*RR[z]: continue
                                    L,M,R=map(sum,(LL,MM,RR))
                                    raw=(key[0],key[1]+N-i,g,key[3]+n,key[4]+N-i)
                                    pp=(hp[0],m,n,hp[1],hp[2],hp[3])
                                    print("finite pair obstruction",pp,"center",tcenter(pp,i,raw),
                                          "i",i,"r,z",r,z,"full ratio",M*M/(L*R),flush=True)
                                    if M*M<L*R:
                                        den=falling(N,g)
                                        print("FULL REVERSAL",tuple(x*C(N,i)/den for x in (L,M,R)),flush=True)
                                        raise SystemExit
                                    break
            print("H",hp,"g",g,"side",("high" if high else "low"),"profiles",len(keys),
                  "exhaustive",exhaustive,dict(cnt),"first",first,flush=True)
            table.cache_clear()

run((1,1,2,1),[2,3,4,5,6,8,10],1000)
run((3,2,1,2),[3,5,7],700)
run((2,4,1,5),[3,6,9],450)
run((4,2,4,1),[5,8],450)
```
