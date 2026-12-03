```python
from functools import cache, lru_cache
from itertools import combinations
from math import comb, gcd
from time import monotonic

# Each off-axis exponent is signed base 256. A dictionary value is a
# polynomial in z evaluated at 2^160, with no carries between coefficients.
W = 160
Z = 1 << W
MASK = Z - 1
t0 = monotonic()

def guard():
    if monotonic() - t0 > 268:
        raise TimeoutError

@cache
def triang(a,b):
    if b-a <= 2:
        return ((),)
    return tuple(tuple(sorted(L+R+tuple(e for e in ((a,c),(c,b)) if e[1]-e[0]>1)))
                 for c in range(a+1,b) for L in triang(a,c) for R in triang(c,b))

def mul(f,g):
    if len(f)>len(g):
        f,g=g,f
    if len(f)==1:
        (k,v),=f.items()
        return {k+l:v*w for l,w in g.items()}
    out={}
    for k,v in f.items():
        for l,w in g.items():
            t=k+l
            out[t]=out.get(t,0)+v*w
    return out

def prod(fs):
    a={0:1}
    for f in sorted(fs,key=len):
        a=mul(a,f)
    return a

@lru_cache(8192)
def digs(p):
    a=[]
    while p:
        a.append(p&MASK)
        p >>= W
    return tuple(a)

@cache
def geom(n):
    rows=[]
    for T in triang(0,n-1):
        steps={e:1<<(8*t) for t,e in enumerate(T)}
        def p(a,b):
            return arc(min(a,b),max(a,b))
        @cache
        def arc(a,b):
            if (a,b)==(0,n-1):
                return {0:Z}
            if b==a+1:
                return {0:1}
            if (a,b) in steps:
                return {steps[a,b]:1}
            c,d=next((c,d) for c,d in T if a<c<b<d or c<a<d<b)
            f=mul(p(a,c),p(b,d))
            for k,v in mul(p(a,d),p(b,c)).items():
                f[k]=f.get(k,0)+v
            return {k-steps[c,d]:v for k,v in f.items()}
        A=tuple(p(0,i) for i in range(1,n-1))
        B=tuple(p(i,n-1) for i in range(1,n-1))
        rows.append((T,A,B))
        arc.cache_clear()
    return rows

def unpack(k,d):
    a=[]
    for _ in range(d):
        x=(k+128)%256-128
        a.append(x)
        k=(k-x)//256
    assert k==0
    return tuple(a)

def lc(p):
    a=digs(p)
    start=next(i for i,v in enumerate(a) if v)
    return all(a[start:]) and all(y*y>=x*z for x,y,z in zip(a,a[1:],a[2:]))

@lru_cache(32768)
def shape(row):
    shift=min(((v&-v).bit_length()-1)//W for v in row if v)
    row=tuple(v>>(W*shift) for v in row)
    ds=tuple(gcd(*digs(v)) if v else 0 for v in row)
    row=tuple(v//d if d else 0 for v,d in zip(row,ds))
    g=gcd(*ds)
    ds=tuple(d//g for d in ds)
    nz=set(row)-{0}
    if len(nz)==1 and lc(next(iter(nz))):
        return tuple(int(bool(v)) for v in row),ds
    while all(v%(Z+1)==0 for v in row):
        new=tuple(v//(Z+1) for v in row)
        if any(c>=Z//2 for v in new for c in digs(v)):
            break
        row=new
    return row,ds

@lru_cache(3)
def records(n,r,s,H):
    lo,hi=max(0,H-s),min(r,H)
    out={}
    for T,A,B in geom(n):
        for i,j in combinations(range(n-2),2):
            guard()
            common=prod([B[i]]*(r-hi)+[B[j]]*(s-H+lo))
            polys=[]
            for h in range(lo,hi+1):
                stub=prod([A[i]]*h+[B[i]]*(hi-h)+[A[j]]*(H-h)+[B[j]]*(h-lo))
                polys.append(mul(common,stub))
            for k in set().union(*polys):
                form,ds=shape(tuple(f.get(k,0) for f in polys))
                bucket=out.setdefault(form,{})
                if ds not in bucket:
                    bucket[ds]=[1,(T,i+1,j+1,unpack(k,n-3))]
                else:
                    bucket[ds][0]+=1
    return out

# At a fixed q, each state gives a triple (x,y,z). For y>0, the
# neighbor/center ratios of a mixture range over the convex hull of
# (x/y,z/y). The maximum product is attained on its boundary, hence on
# a segment between two states. A zero center with an occupied neighbor
# and an opposite occupied neighbor in another state fails the pair test.
@lru_cache(65536)
def universal(terms):
    active=tuple(sorted(set(terms)-{0}))
    if not active:
        return True
    if not lc_support(sum(active)):
        return False
    seq=[(0,)+digs(p)+(0,) for p in active]
    width=max(map(len,seq))
    seq=[s+(0,)*(width-len(s)) for s in seq]
    for q in range(1,width-1):
        t=[s[q-1:q+2] for s in seq]
        D=[y*y-x*z for x,y,z in t]
        if min(D)<0:
            return False
        for i,j in combinations(range(len(t)),2):
            x,y,z=t[i]
            X,Y,V=t[j]
            B=2*y*Y-x*V-z*X
            if B<0 and B*B>4*D[i]*D[j]:
                return False
    return True

def lc_support(p):
    a=digs(p)
    return all(a[next(i for i,v in enumerate(a) if v):])

def run(n,r,s,H):
    L=records(6,r,s,H)
    R=records(n,s,r,H)
    weights=tuple(comb(r,h)*comb(s,H-h) for h in range(max(0,H-s),min(r,H)+1))
    count=nsig=uncertain=fallback=unresolved=0
    first=None
    for l,lb in L.items():
        guard()
        lcount=sum(x[0] for x in lb.values())
        for rev,rb in R.items():
            terms=tuple(a*b for a,b in zip(l,rev[::-1]))
            if not any(terms):
                continue
            count+=lcount*sum(x[0] for x in rb.values())
            nsig+=1
            if universal(terms):
                continue
            uncertain+=1
            for dl,(_,el) in lb.items():
                for dr,(_,er) in rb.items():
                    fallback+=1
                    P=sum(w*a*b*p for w,a,b,p in zip(weights,dl,dr[::-1],terms))
                    if not lc(P):
                        # Factoring out an LC polynomial was only sufficient.
                        # A reduced failure must be rebuilt from the raw records.
                        unresolved+=1
                        if first is None:
                            first=(el,er,digs(P))
    print("A,H,r,s",n+1,H,r,s,"half shapes",len(L),len(R),
          "full slices,shape pairs,not universal,exact fallback,reduced failures",
          count,nsig,uncertain,fallback,unresolved,"first",first,
          "elapsed",round(monotonic()-t0,1),flush=True)

for n in (6,8):
    mx=0
    for T,A,B in geom(n):
        for f in A+B:
            mx=max(mx,sum(sum(digs(v)) for v in f.values()))
            assert all(max(map(abs,unpack(k,n-3)))<=1 for k in f)
    assert (2*mx*mx)**16 < Z

try:
    for r,s in ((3,2),(3,3),(1,8),(2,5),(4,4),(5,5),(8,8)):
        for H in (1,2):
            for n in (6,8):
                run(n,r,s,H)
except TimeoutError:
    print("Time budget reached; only completed rows reported.",flush=True)
```
