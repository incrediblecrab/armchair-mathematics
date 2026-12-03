```python
from collections import Counter
from functools import cache
from itertools import permutations
from sympy.polys.rings import ring
from sympy import ZZ
from time import monotonic

# Symbolic first-row length: a=7+z, U=q^z. Divide out the common
# principal-specialization factor prod_{j=1}^{a-5}(q^j-t).
B,q,t,U=ring("q,t,U",ZZ)
one=B.one
@cache
def binomfac(key):
    i,j,k=key
    return one-q**i*t**j*U**k

@cache
def strips(p,r):
    if not r: return (p,)
    if not p: return ()
    gap=p[0]-(p[1] if len(p)>1 else 0)
    return tuple(((p[0]-k,) if p[0]>k else ())+v
                 for k in range(min(r,gap)+1) for v in strips(p[1:],r-k))

@cache
def cells(p):
    return {(i,j):(v-1-j,sum(w>j for w in p[i+1:]))
            for i,v in enumerate(p) for j in range(v)}

@cache
def edge(p,v):
    # For columns j>=3 in the long row, telescope the prime-hook ratio.
    # Row lengths p[0],v[0] here have had z subtracted from them.
    cp,cv=cells(p),cells(v)
    new=cp.keys()-cv.keys()
    rows={i for i,j in new}
    cols={j for i,j in new}
    w=Counter()
    for (i,j),(a,l) in cp.items():
        if not i and j>=3: continue
        prime=i in rows and j not in cols
        w[a+prime,l+(not prime),int(i==0)]+=1
        if (i,j) in cv:
            b,k=cv[i,j]
            w[b+prime,k+(not prime),int(i==0)]-=1
    e=p[0]-v[0]
    for h in range(e):
        w[v[0]-2+h,0,1]+=1
        w[h+1,0,0]-=1
        w[h,1,0]+=1
    return tuple((key,m) for key,m in w.items() if m)

def reduce_frac(x,den):
    if not x: return B.zero,Counter()
    out=Counter(den)
    for key,m in sorted(den.items(),reverse=True):
        f=binomfac(key)
        for _ in range(m):
            quo,rem=x.div(f)
            if rem: break
            x=quo
            out[key]-=1
    return x,+out

def add(fracs):
    den=Counter()
    for x,d in fracs: den |= d
    out=B.zero
    for x,d in fracs:
        for key,m in (den-d).items():
            x=x*binomfac(key)**m
        out+=x
    return reduce_frac(out,den)

@cache
def F(p,rho):
    if not rho:
        x=one-t
        for j in range(3,p[0]):
            x=x*(q**j*U-t)
        for i,j in cells(p):
            if i: x=x*(q**j-t**(i+1))
        return x,Counter()
    ans=[]
    for v in strips(p,rho[0]):
        x,den=F(v,rho[1:])
        w=Counter(dict(edge(p,v)))
        w.subtract(den)
        for key,m in (+w).items():
            x=x*binomfac(key)**m
        ans.append(reduce_frac(x,-w))
    return add(ans)

def coefficient(eta):
    w=Counter()
    for i in range(sum(eta)+1):
        for v in strips(eta,i):
            for perm in permutations(range(len(v))):
                hs=[a-j+perm[j] for j,a in enumerate(v)]
                if min(hs,default=0)>=0:
                    inv=sum(a>b for j,a in enumerate(perm) for b in perm[j+1:])
                    w[tuple(sorted(filter(None,hs),reverse=True))]+=(-1)**(inv+i)
    ans=[]
    for rho,c in w.items():
        if c:
            x,den=F((7,3,2,1),rho)
            ans.append((x*c,den))
    return add(ans)

def normalized(x,den,z,d):
    # Signed, t-reversed residual; t degree at most S=21 for the
    # reduced polynomial before putting over the common denominator.
    exps=Counter()
    for (h,j,u),v in x.items():
        exps[h+u*z+d*(21-j)]-=int(v)  # 11 residual boxes
    widths=[1]*11
    shift=0
    sg=1
    for (h,j,u),m in den.items():
        e=h+u*z-j*d
        if not e: return None
        if e<0:
            shift-=e*m
            sg*=(-1)**m
        widths.extend([abs(e)]*m)
    lo=min(exps)
    v=[0]*(max(exps)-lo+1)
    for h,c in exps.items(): v[h-lo]=c*sg
    for k in widths:
        for i in range(k,len(v)): v[i]+=v[i-k]
        assert not any(v[-k:]), (z,d,den,k)
        if len(v)<=k: return (0,[])
        del v[-k:]
    return lo+shift,v

def run():
    start=monotonic()
    etas=[(1,),(2,),(1,1),(3,),(2,1),(1,1,1),
          (4,),(3,1),(2,2),(2,1,1),(1,1,1,1)]
    for eta in etas:
        x,den=coefficient(eta)
        bounds=tuple((min(h[i] for h in x),max(h[i] for h in x)) for i in range(3))
        tried=singular=neg=0
        for z in (0,1,4,11,30,100):
            for d in sorted({1,2,3,4,5,7,11,21,50,7+z,8+z}):
                v=normalized(x,den,z,d)
                if v is None:
                    singular+=1
                else:
                    tried+=1
                    if v[1] and min(v[1])<0:
                        neg+=1
                        # Only a negative coefficient after multiplication by the core counts.
                        g=v[1]
                        for j in range(1,7+z-4):
                            h=j+d
                            g=g+[0]*(h-1)
                            old=g.copy()
                            for i in range(1,len(g)):
                                g[i]+=g[i-1]-(old[i-h] if i>=h else 0)
                        if min(g)<0:
                            i=next(i for i,c in enumerate(g) if c<0)
                            a=7+z
                            n=a+6
                            lam=tuple(j+1 for j in eta)+(1,)*(n-sum(eta)-len(eta))
                            print("NEGATIVE",(a,3,2,1),lam,d,v[0]+i-d*(a+16),g[i])
                            return
        print("eta",eta,"support",len(x),"degree ranges",bounds,
              "remaining denominator",dict(den),"tested",tried,
              "singular",singular,"negative residuals",neg,
              "sec",round(monotonic()-start,1),flush=True)

run()
```
