```python
from pathlib import Path
import tempfile, sys
work = Path(tempfile.mkdtemp(prefix="mac18_"))
(work / "experiment.py").write_text(r'''
from collections import Counter
from functools import cache
from itertools import accumulate, product
import numpy as np

@cache
def parts(n, w=18):
    if n == 0:
        return ((),)
    return tuple((i,)+s for i in range(min(n,w),0,-1) for s in parts(n-i,i))

@cache
def prefix(x):
    return tuple(accumulate(x))

@cache
def dom(x,y):
    return len(x)<=len(y) and all(a>=b for a,b in zip(prefix(x),prefix(y)))

@cache
def hook(x):
    return Counter((w-j,1+sum(v>=j for v in x[i+1:]))
                   for i,w in enumerate(x) for j in range(1,w+1))

def classify(n):
    counts=Counter()
    todo=[]
    for x in parts(n):
        for y in parts(n):
            if not dom(x,y):
                counts["not dominated"]+=1
                continue
            if len(x)==len(y):
                reason="equal length"
            elif any(a==b for a,b in zip(prefix(x),prefix(y)[:-1])):
                reason="proper prefix"
            elif x[0]*len(y)<2*n:
                xc=tuple(x[0]-v for v in reversed(x+(0,)*(len(y)-len(x))) if v!=x[0])
                missing=hook(xc)-hook(x)
                missing.pop((0,1),None)  # [1]_t=1
                reason="smaller complement" if not missing else "survivor"
            else:
                reason="survivor"
            if reason=="survivor" and y[0]==1:
                reason="column"
            counts[reason]+=1
            if reason=="survivor":
                todo.append((x,y))
    return counts,todo

# A 2D coefficient array is indexed by (q-degree,t-degree).
# Object arrays use Python integers, also during division and differences.
one=np.array([[1]],dtype=object)
zero=np.array([[0]],dtype=object)

def trim(f):
    i,j=np.nonzero(f)
    return f[:max(i)+1,:max(j)+1] if len(i) else zero

def plus(f,g,sign=1):
    a,b=f.shape
    c,d=g.shape
    h=np.zeros((max(a,c),max(b,d)),dtype=object)
    h[:a,:b]=f
    if sign==1: h[:c,:d]+=g
    else: h[:c,:d]-=g
    return h

def times(f,hooks):
    for (a,b),e in hooks.items():
        for _ in range(e):
            c,d=f.shape
            g=np.zeros((a+c,b+d),dtype=object)
            g[:c,:d]=f
            g[a:,b:]-=f
            f=g
    return f

def divide1(f,a,b):
    if f is zero: return f
    c,d=f.shape
    C,D=c-a,d-b
    assert C>0 and D>0 and a+b>0,(f.shape,a,b)
    g=f[:C,:D].copy()
    i,j=a,b
    while i<C and j<D:
        g[i:,j:]+=g[:C-i,:D-j].copy()
        i*=2
        j*=2
    # Check all discarded edge coefficients, not merely the Taylor prefix.
    h=f.copy()
    h[:C,:D]-=g
    h[a:,b:]+=g
    assert not h.any(),("inexact division",f.shape,a,b)
    return g

def over(f,hooks):
    for (a,b),e in hooks.items():
        for _ in range(e):
            f=divide1(f,a,b)
    return f

@cache
def bfac(y):
    return Counter((0,j) for m in Counter(y).values() for j in range(1,m+1))

@cache
def strips_down(y,r):
    m=Counter(y)
    vals=tuple(m)
    out=[]
    for take in product(*(range(min(m[v],r)+1) for v in vals)):
        if sum(take)!=r: continue
        z=[]
        fac=Counter()
        for v,h in zip(vals,take):
            z.extend([v]*(m[v]-h))
            if v>1: z.extend([v-1]*h)
            # [m_v choose h]_t, factored into binomials 1-t^j.
            for j in range(1,h+1):
                fac[0,m[v]-h+j]+=1
                fac[0,j]-=1
        out.append((tuple(sorted(z,reverse=True)),fac))
    return out

@cache
def strips_up(a,r):
    return tuple(z for z in parts(sum(a)+r) if len(z)>=len(a)
                 and all(v-u in (0,1) for u,v in zip(a+(0,)*(len(z)-len(a)),z)))

@cache
def source(x):
    r=x.count(x[0])
    a=tuple(v-(i<r) for i,v in enumerate(x) if v-(i<r)>0)
    first=hook(x).copy()
    first.subtract(hook(a))
    others=[]
    for z in strips_up(a,r):
        if z==x: continue
        fac=hook(x).copy()
        fac.subtract(hook(z))
        aa=a+(0,)*(len(z)-len(a))
        changed={i for i in range(len(z)) if aa[i]!=z[i]}
        cols={z[i] for i in changed}
        # c_x/c_z times Macdonald's vertical-strip psi'_{z/a}:
        # b_z(s)/b_a(s) in changed columns and unchanged rows.
        for i,v in enumerate(a):
            if i in changed: continue
            for j in cols:
                if j>v: continue
                A=v-j
                L=sum(w>=j for w in a[i+1:])
                M=sum(w>=j for w in z[i+1:])
                fac[A,M+1]+=1; fac[A+1,M]-=1
                fac[A,L+1]-=1; fac[A+1,L]+=1
        others.append((z,fac))
    return a,r,first,others

@cache
def E(x,y):
    # E=[P_y(t)]J_x(q,t); clear one common denominator per recurrence.
    if not dom(x,y): return zero
    if x==y: return times(one,hook(x))
    a,r,first,others=source(x)
    terms=[]
    for eta,hl in strips_down(y,r):
        if not dom(a,eta): continue
        f=first.copy()
        f.update(hl)
        terms.append((E(a,eta),f,1))
    for z,f in others:
        if dom(z,y):
            terms.append((E(z,y),f,-1))
    den=Counter()
    for _,f,_ in terms:
        den |= -f
    ans=zero
    for g,f,s in terms:
        ans=plus(ans,times(g,den+f),s)
    return over(trim(ans),den)

def strip(D,m):
    i,j=np.nonzero(D)
    u,v=int(min(i)),int(min(j))
    R=D[u:,v:]
    h=0
    while m and not np.any(R.sum(axis=1)):
        R=divide1(R,0,1)
        m-=1
        h+=1
    return R,m,(u,v,h)

def at(R,m,k):
    A,B=np.array(R.shape)-1
    a=np.zeros(int(k*A+B+1),dtype=object)
    for i,row in enumerate(R):
        a[k*i:k*i+B+1]+=row
    for _ in range(m):
        a=a.cumsum()
        assert a[-1]==0,("nonpolynomial",k)
        a=a[:-1]
    return a

def cert(R,m):
    A,B=(s-1 for s in R.shape)
    if not m and (R>=0).all():
        return ("pass",0,0,0)
    h=max(1,m)
    sample={}
    for k in range(1,B+3+h):
        f=at(R,m,k)
        neg=np.flatnonzero(f<0)
        if len(neg):
            d=int(neg[0])
            return ("negative",k,d,f[d])
        if k>=B+1:
            sample[k]=np.pad(f,(0,m),constant_values=0)
    # Derivative tests follow from exact division at >=m distinct k.
    # Bands: polynomials in k of degree at most m-1.
    bands=np.array([[sample[k][k*i:k*i+B+1] for i in range(A+1)]
                    for k in range(B+3,B+3+h)],dtype=object)
    for p in range(h):
        if np.any(bands[0]<0):
            return ("inconclusive band",p)
        bands=np.diff(bands,axis=0)
    # Gaps: polynomial in u,v of total degree at most m-1.
    gaps=np.zeros((h,h,A),dtype=object)
    for u in range(h):
        for v in range(h-u):
            k=B+1+u+v
            gaps[u,v]=sample[k][np.arange(A)*k+B+u]
    for j in range(h):
        g=gaps[:h-j,0]
        for i in range(h-j):
            if np.any(g[0]<0):
                return ("inconclusive gap",i,j)
            g=np.diff(g,axis=0)
        gaps=np.diff(gaps,axis=1)
    return ("pass",B+2,(A+1)*(B+1),A)

def compute(x,y,detail=False):
    D=over(E(x,y),bfac(y))
    R,m,shift=strip(D,sum(x)-len(y))
    status=cert(R,m)
    restored=False
    if status[0]!="pass":
        G=bfac(y).copy()
        G[0,1]-=len(y)
        RG=over(times(R,+G),-G)
        status=cert(RG,m)
        restored=True
    if detail:
        print("D: bidegree",tuple(s-1 for s in D.shape),"terms",np.count_nonzero(D),
              "removed (q,t,1-t) powers",shift,"remaining denominator",m,flush=True)
        for k in (1,2,3,7):
            f=at(E(x,y),sum(x),k)
            ii=np.flatnonzero(f)
            print("actual C",k,"support endpoints",int(ii[0]),int(ii[-1]),
                  "nonzero",len(ii),"endpoint values",f[ii[0]],f[ii[-1]],
                  "minimum on support interval",min(f[ii[0]:ii[-1]+1]),
                  "sum",sum(f),flush=True)
    return status,restored,shift
''')
sys.path.insert(0,str(work))
import experiment as ex
print("workspace",work,flush=True)
for n in (17,18):
    counts,survivors=ex.classify(n)
    print(n,dict(counts),"dominated",sum(counts.values())-counts["not dominated"],flush=True)
x,y=(9,6,3),(6,6,3,3)
assert (x,y) in survivors
print("focus",x,y,ex.compute(x,y,True),flush=True)
```
