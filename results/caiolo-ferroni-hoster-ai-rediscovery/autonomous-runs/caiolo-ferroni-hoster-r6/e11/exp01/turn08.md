```python
from math import comb
from functools import cache
import sympy as sp

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def stable(L):
    return tuple((-1)**i*C(L+1-i,i) for i in range((L+1)//2+1))

def pinned(r,ell):
    N=r-1+int(ell!=0)
    d=(r-1)//2
    pref={0:(1,)}
    rows=[[0]*(d+1) for t in range(N+1)]
    for j in [*range(1,r-1),r]:
        end=min(j,r-1)
        out=[0]*(d+1)
        for p,f in pref.items():
            if p and j-p<2: continue
            marked=p<ell<=end
            h=end-p+int(marked)
            tot=end+int(0<ell<=end)
            w=2*(ell-p) if marked else 1
            fac=stable(max(0,j-p-2-int(p>0)))
            if j<r:
                mul=w*C(tot,h)
                for i,x in enumerate(f):
                    for v,y in enumerate(fac):
                        out[i+v+1]+=x*y*mul
            else:
                g=[0]*(d+1)
                for i,x in enumerate(f):
                    for v,y in enumerate(fac):
                        g[i+v]+=x*y*w
                for t in range(N-h+1):
                    mul=C(N-t,h)
                    for i,x in enumerate(g): rows[t][i]+=mul*x
        if j<r:
            while len(out)>1 and not out[-1]: out.pop()
            pref[j]=tuple(out)
    return rows

@cache
def eul(n):
    if n<=1: return (1,)
    p=eul(n-1)
    return tuple((i+1)*(p[i] if i<len(p) else 0)
                 +(n-i)*(p[i-1] if i else 0) for i in range(n))

def aug(n):
    p=[1]+[0]*n
    for i in range(1,n+1):
        for j,v in enumerate(eul(i)): p[1+j]+=C(n,i)*v
    return tuple(p)

def gamma(p):
    p=list(p); d=len(p)-1; out=[]
    for j in range(d//2+1):
        v=p[j]; out.append(v)
        for i in range(d-2*j+1): p[j+i]-=v*C(d-2*j,i)
    assert not any(p)
    return tuple(out)

BITS=150
DEN=1<<BITS
z=sp.Symbol("z")

@cache
def boxes(p):
    q=sp.Poly.from_list([(-1)**i*v for i,v in reversed(list(enumerate(p)))],z)
    intervals=q.intervals(eps=sp.Rational(1,DEN))
    assert len(intervals)==q.degree() and all(m==1 and a>0 for (a,b),m in intervals)
    return tuple((int(sp.floor(a*DEN)),int(sp.ceiling(b*DEN))) for (a,b),m in intervals)

def sgn(p,box,j):
    # Fixed-point interval Horner; a negative answer certifies a wrong sign.
    a,b=box
    L=U=p[-1]*DEN
    for c in p[-2::-1]:
        low=-(U*(b if U>=0 else a))
        high=-(L*(a if L>=0 else b))
        L=(c<<BITS)+(low>>BITS)
        U=(c<<BITS)-((-high)>>BITS)
    if j%2: L,U=-U,-L
    return 1 if L>0 else -1 if U<0 else 0

def first_bad(rows,nodes):
    for j,box in enumerate(nodes,1):
        for key,p in rows:
            v=sgn(p,box,j)
            if v!=1: return (j,key,v)
    return None

names=("Euler(r-2)","Euler(r-1), first gaps","augEuler(r-2), first gaps")
passed={name:[[],[],[]] for name in names}
examples={}
for r in range(5,41):
    d=(r-1)//2
    pref=[]; newton=[]; extremes=[]
    for ell in range(r):
        P=pinned(r,ell); N=len(P)-1
        acc=[0]*(d+1)
        for t,p in enumerate(P):
            acc=[x+y for x,y in zip(acc,p)]
            pref.append(((ell,t),acc))
        for i in range(N+1):
            # For m>=2, the unnormalized weight of P_t is
            # binom(m+N-t-1,N-t). Its coefficient of binom(m-2,i)
            # is binom(N-t+1,i+1), by Vandermonde.
            pp=tuple(sum(C(N-t+1,i+1)*v for t,v in enumerate(col))
                     for col in zip(*P))
            newton.append(((ell,i),pp))
            if i in (0,N): extremes.append(((ell,2 if not i else "infinity"),pp))
    rankresult=[]
    for name,p in zip(names,(eul(r-2),eul(r-1),aug(r-2))):
        nodes=boxes(gamma(p))[:d-1]
        assert len(nodes)==d-1
        er=first_bad(pref,nodes)
        if er is None:
            e2=e3=None
        else:
            e2=first_bad(newton,nodes)
            e3=first_bad(extremes,nodes) if e2 else None
        for i,e in enumerate((er,e2,e3)):
            if e is None: passed[name][i].append(r)
            elif (name,i) not in examples: examples[name,i]=(r,e)
        rankresult.append("prefix" if er is None else "all m>=2" if e2 is None
                          else "boundary failure" if e3 else "inconclusive")
    print(r,rankresult,flush=True)
for name in names:
    print(name)
    for i,label in enumerate(("prefix cone","all m via Newton cone","m=2 and limit")):
        print(label,"certified ranks",passed[name][i],
              "first nonpass",examples.get((name,i)))
```
