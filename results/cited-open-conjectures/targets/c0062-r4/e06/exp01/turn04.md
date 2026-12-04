```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import comb, factorial, prod
from time import monotonic
import numpy as np

start = monotonic()

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((j,)+p for j in range(1,min(n,cap)+1) for p in parts(n-j,j))

@cache
def trans(p):
    return tuple(sum(x>=j for x in p) for j in range(1,max(p,default=0)+1))

@cache
def pref(p):
    return tuple(accumulate(p))

def dominates(l,v):
    return all(a>=b for a,b in zip(pref(l)+(sum(l),)*len(v),pref(v)))

def core(l,v):
    return len(l)<len(v) and all(a>b for a,b in zip(pref(l)+(sum(l),)*len(v),pref(v)[:-1]))

def add(p,q):
    r=list(p)+[0]*max(0,len(q)-len(p))
    for j,c in enumerate(q): r[j]+=c
    return tuple(r)

def mul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,c in enumerate(p):
        for j,d in enumerate(q): r[i+j]+=c*d
    return tuple(r)

@cache
def gauss(n,r):
    assert 0<=r<=n
    return (1,) if r in (0,n) else add(gauss(n-1,r),(0,)*(n-r)+gauss(n-1,r-1))

@cache
def pieri(p,r):
    ans=[]
    for h in parts(sum(p)+r,sum(p)+r):
        if len(h)<len(p) or any(x-y not in (0,1) for x,y in zip(h,p+(0,)*r)):
            continue
        hp,pp=trans(h)+(0,),trans(p)+(0,)*sum(h)
        pol=(1,)
        for i in range(len(hp)-1):
            pol=mul(pol,gauss(hp[i]-hp[i+1],hp[i]-pp[i]))
        ans.append((h,pol))
    return ans

@cache
def elementary(cols):
    if not cols: return {():(1,)}
    z={}
    for p,w in elementary(cols[:-1]).items():
        for h,v in pieri(p,cols[-1]):
            z[h]=add(z.get(h,()),mul(w,v))
    return z

def ev(p,B):
    a=0
    for v in reversed(p): a=a*B+v
    return a

@cache
def masks(s,r):
    if r==0: return (0,)
    if r==s.bit_count(): return (s,)
    b=s&-s
    return masks(s-b,r)+tuple(b+x for x in masks(s-b,r-1))

def moments(l,targets,width):
    n=sum(l)
    cells=[(i,j) for i in reversed(range(len(l))) for j in range(l[i])]
    att=[sum(1<<z for z,(u,v) in enumerate(cells)
             if (u==i and v>j) or (u==i-1 and v<j)) for i,j in cells]
    up=[1<<cells.index((i+1,j)) if (i+1,j) in cells else 0 for i,j in cells]
    stride=1+sum(i*x for i,x in enumerate(l))
    w=factorial(n).bit_length()+1
    ws=w*stride
    wt=[ws*(l[i]-j-1)+w*sum(y>j for y in l[i:]) for i,j in cells]
    size=1<<n
    U,D,inside=([0]*size for _ in range(3))
    for s in range(1,size):
        bit=s&-s
        i,z=bit.bit_length()-1,s-bit
        U[s],D[s],inside[s]=U[z]|up[i],D[z]+wt[i],inside[z]+(att[i]&z).bit_count()

    # Each table counts attacks from a chosen half-mask to all occupied cells.
    cut=n//2
    lowmask=(1<<cut)-1
    def table(ids):
        mat=np.zeros((1<<len(ids),size),dtype=np.uint8)
        hits=[np.fromiter(((s&att[i]).bit_count() for s in range(size)),np.uint8,size) for i in ids]
        for j in range(1,len(mat)):
            b=j&-j
            np.add(mat[j-b],hits[b.bit_length()-1],out=mat[j])
        return mat.T.tobytes()
    low,high=table(range(cut)),table(range(cut,n))
    hi=n-cut
    @cache
    def fill(s,alpha):
        if len(alpha)==1: return 1<<(ws*inside[s])
        tail=alpha[1:]
        u,v=s<<cut,s<<hi
        z=0
        for t in masks(s,alpha[0]):
            rest=s^t
            shift=ws*(low[u+(t&lowmask)]+high[v+(t>>cut)])+D[U[t]&rest]
            z+=fill(rest,tail)<<shift
        return z

    aq=sum(comb(i,2) for i in l)
    off=ws*sum(comb(i,2) for i in l[1:])
    mask=(1<<w)-1
    B=1<<width
    M={}
    for v in targets:
        alpha=trans(v)
        raw=fill(size-1,alpha)
        assert raw==(raw>>off)<<off
        raw>>=off
        cols=[]
        total=0
        for a in range(aq+1):
            p=[]
            for b in range(stride):
                p.append(raw&mask); raw>>=w
            total+=sum(p)
            cols.append(ev(p,B))
        assert not raw and total==factorial(n)//prod(factorial(i) for i in alpha)
        M[v]=cols
    fill.cache_clear()
    return M

def unpack(x,width):
    half=1<<(width-1)
    p=[]
    while x:
        v=((x+half)&(2*half-1))-half
        p.append(v)
        x=(x-v)>>width
    return p

def prepare(l,m,row,width,full):
    pieces=[(a,unpack(x,width)) for a,x in enumerate(row) if x]
    lo=pieces[0][0]
    bot=min(next(i for i,c in enumerate(p) if c) for a,p in pieces)
    rows={a-lo:p[bot:] for a,p in pieces}
    if full:
        for mult in Counter(m).values():
            for j in range(2,mult+1):
                for a,p in rows.items(): rows[a]=list(mul(p,(1,)*j))
    h=sum(l)-len(m)
    while h and all(sum(p)==0 for p in rows.values()):
        rows={a:list(accumulate(p))[:-1] for a,p in rows.items()}
        h-=1
    return [(a,b,c) for a,p in rows.items() for b,c in enumerate(p) if c],h,lo,bot

def newton(p):
    while p:
        if p[0]<0: return False
        p=[y-x for x,y in zip(p,p[1:])]
    return True

def gridok(g):
    while g:
        if not newton(g[0]): return False
        g=[[y-x for x,y in zip(p,q)] for p,q in zip(g,g[1:])]
    return True

def at(J,h,lo,bot,k,d):
    d-=lo*k+bot
    if not h: return sum(c for a,b,c in J if a*k+b==d)
    return sum(c*comb(d-a*k-b+h-1,h-1) for a,b,c in J if a*k+b<=d)

def check(J,h,lo,bot,extra=0):
    stats=Counter()
    if not h:
        if all(c>=0 for a,b,c in J):
            stats["bivariate"]+=1
            return None,stats
        f=Counter()
        for a,b,c in J: f[a,b]+=c; f[a,b+1]-=c
        J,h=[(a,b,c) for (a,b),c in f.items() if c],1
    A=max(a for a,b,c in J)
    B=max(b for a,b,c in J)
    K=B+1+extra*h
    T=[]
    for k in range(1,K+h):
        r=[0]*(1+max(A*k+B,(A+1)*k-1 if k>=K else 0))
        for a,b,c in J: r[a*k+b]+=c
        for _ in range(h):
            r=list(accumulate(r))
            assert r[-1]==0
        if min(r)<0:
            i=next(i for i,v in enumerate(r) if v<0)
            return ("negative",k,lo*k+bot+i),stats
        if k<K: stats["entries"]+=len(r)
        else: T.append(r)
    for a in range(A+1):
        for b in range(K-1):
            if not newton([r[a*(K+i)+b] for i,r in enumerate(T)]):
                k=K+h+1
                return ("mixed line",k,(lo+a)*k+bot+b),stats
            stats["lines"]+=1
        g=[[T[x+y][a*(K+x+y)+K-1+x] for y in range(h-x)] for x in range(h)]
        if not gridok(g):
            x,y=h+1,h+2
            k=K+x+y
            return ("mixed gap",k,(lo+a)*k+bot+K-1+x),stats
        stats["gaps"]+=1
    return None,stats

def degree(n,lower,upper):
    ps=sorted(parts(n,n))
    E={v:elementary(trans(v)) for v in ps}
    bound={}
    for v in ps:
        assert E[v][v]==(1,)
        bound[v]=factorial(n)//prod(factorial(i) for i in trans(v))+sum(
             sum(w)*bound[u] for u,w in E[v].items() if u!=v)
    width=max(x.bit_length() for x in bound.values())+2
    B=1<<width
    pe={v:[(u,ev(w,B)) for u,w in E[v].items() if u!=v] for v in ps}
    tally=Counter()
    issues=[]
    for l in ps:
        if not lower<=l[0]<=upper: continue
        cores={v for v in ps if core(l,v)}
        if not cores: continue
        if len(l)==1:
            tally["known row"]+=len(cores)
            continue
        col=(1,)*n
        assert col in cores
        tally["known column"]+=1
        cores.remove(col)
        if not cores: continue
        targets=[v for v in ps if dominates(l,v) and v[0]<l[0]]
        C=moments(l,targets,width)
        for v in targets:
            row=C[v]
            for u,e in pe[v]:
                for a,c in enumerate(C[u]):
                    row[a]-=c*e
            if v==col:
                aq=sum(comb(x,2) for x in l)
                assert all(x==(a==aq) for a,x in enumerate(row))
            if l==(6,3,2,1,1) and v==(5,4,1,1,1,1):
                # Full bivariate identity, testing a split with two off-diagonal factors.
                bmu=prod(1-B**j for m in Counter(v).values() for j in range(1,m+1))
                ref=[0,0,(1-B)**2,(1-B)**2*(1+B)]
                for a,b in [(1,1)]+[(0,i) for i in range(1,5)]+[
                        (5,5),(4,3),(3,2),(2,4),(1,2),(0,1)]:
                    z=ref+[0]*a
                    for i,c in enumerate(ref): z[i+a]-=B**b*c
                    ref=z
                actual=[x*bmu for x in row]
                assert actual[:len(ref)]==ref and not any(actual[len(ref):])
                print("split control",l,v,"passed",flush=True)
            if v not in cores: continue
            for full,extra in ((False,0),(True,0),(True,2)):
                prep=prepare(l,v,row,width,full)
                f,stats=check(*prep,extra)
                if f is None:
                    tally.update(stats)
                    tally["computed"]+=1
                    tally["full factor"]+=int(full)
                    break
                if full:
                    value=at(*prep,*f[-2:])
                    if value<0: break
            if f:
                issues.append((l,v,*f,at(*prepare(l,v,row,width,True),*f[-2:])))
                print("UNRESOLVED",issues[-1],flush=True)
            if (l,v)==((5,4,3,1),(3,3,2,2,2,1)):
                prep=prepare(l,v,row,width,True)
                J,h,lo,bot=prep
                k=23
                vals=[at(*prep,k,d) for d in range(lo*k+bot+max(a*k+b for a,b,c in J)+1)]
                supp=[i for i,c in enumerate(vals) if c]
                i,j=supp[0],supp[-1]
                print("witness",l,v,k,i,j,"zeros",j-i+1-len(supp),"ends",vals[i:i+3],
                      vals[j-2:j+1],"maximum",max(vals),flush=True)
    print("degree",n,"source widths",lower,upper,dict(tally),"unresolved",len(issues),
          "elapsed",round(monotonic()-start,2),flush=True)
    return tally

total=Counter()
for lower,upper in [(1,3),(4,4),(5,5),(6,6),(7,8),(9,13)]:
    total.update(degree(13,lower,upper))
print("degree 13 total",dict(total),flush=True)
if monotonic()-start<225:
    degree(14,1,3)
```
