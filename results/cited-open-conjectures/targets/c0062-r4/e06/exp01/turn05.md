```python
from functools import cache
from itertools import accumulate
from collections import Counter
from math import comb, factorial, prod
from time import monotonic
import numpy as np

start = monotonic()

@cache
def parts(n, cap):
    if not n:
        return ((),)
    return tuple((i,)+p for i in range(1,min(cap,n)+1) for p in parts(n-i,i))

@cache
def tr(p):
    return tuple(sum(i>=j for i in p) for j in range(1,max(p,default=0)+1))

@cache
def pref(p):
    return tuple(accumulate(p))

def le(v,l):
    return all(x<=y for x,y in zip(pref(v),pref(l)+(sum(l),)*len(v)))

def core(l,v):
    return len(l)<len(v) and all(x<y for x,y in zip(pref(v)[:-1],pref(l)+(sum(l),)*len(v)))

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
def strip(p,r):
    ans=[]
    for h in parts(sum(p)+r,sum(p)+r):
        if len(h)<len(p) or any(x-y not in (0,1) for x,y in zip(h,p+(0,)*r)): continue
        hp,pp=tr(h)+(0,),tr(p)+(0,)*sum(h)
        pol=(1,)
        for i in range(len(hp)-1):
            pol=mul(pol,gauss(hp[i]-hp[i+1],hp[i]-pp[i]))
        ans.append((h,pol))
    return ans

@cache
def elem(p):
    if not p: return {():(1,)}
    z={}
    for v,w in elem(p[:-1]).items():
        for h,e in strip(v,p[-1]): z[h]=add(z.get(h,()),mul(e,w))
    return z

def ev(p,B):
    a=0
    for v in reversed(p): a=a*B+v
    return a

@cache
def subsets(s,r):
    if r==0: return (0,)
    if r==s.bit_count(): return (s,)
    b=s&-s
    return subsets(s-b,r)+tuple(b+x for x in subsets(s-b,r-1))

def moments(l,targets,width):
    n=sum(l)
    cells=[(i,j) for i in reversed(range(len(l))) for j in range(l[i])]
    att=[sum(1<<z for z,(u,v) in enumerate(cells)
             if (u==i and v>j) or (u==i-1 and v<j)) for i,j in cells]
    above=[1<<cells.index((i+1,j)) if (i+1,j) in cells else 0 for i,j in cells]
    stride=1+sum(i*x for i,x in enumerate(l))
    w=factorial(n).bit_length()+1
    ws=w*stride
    wt=[ws*(l[i]-j-1)+w*sum(y>j for y in l[i:]) for i,j in cells]
    size=1<<n
    U,D,inside=([0]*size for _ in range(3))
    for s in range(1,size):
        bit=s&-s
        i,z=bit.bit_length()-1,s-bit
        U[s],D[s],inside[s]=U[z]|above[i],D[z]+wt[i],inside[z]+(att[i]&z).bit_count()

    cut=n//2
    lowmask=(1<<cut)-1
    indices=np.arange(size,dtype=np.uint32)
    pop=np.array([i.bit_count() for i in range(size)],dtype=np.uint8)
    def table(ids):
        mat=np.zeros((1<<len(ids),size),dtype=np.uint8)
        hits=[pop[indices&att[i]] for i in ids]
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
        for t in subsets(s,alpha[0]):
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
        alpha=tr(v)
        raw=fill(size-1,alpha)
        assert raw==(raw>>off)<<off
        raw>>=off
        row=[]
        total=0
        for a in range(aq+1):
            p=[]
            for _ in range(stride):
                p.append(raw&mask); raw>>=w
            total+=sum(p)
            row.append(ev(p,B))
        assert not raw and total==factorial(n)//prod(factorial(i) for i in alpha)
        M[v]=row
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

def at(J,h,lo,bot,k,d):
    d-=lo*k+bot
    if not h: return sum(c for a,b,c in J if a*k+b==d)
    return sum(c*comb(d-a*k-b+h-1,h-1) for a,b,c in J if a*k+b<=d)

def spec(J,h,k,top):
    r=[0]*(top+1)
    for a,b,c in J: r[a*k+b]+=c
    for _ in range(h):
        r=list(accumulate(r))
        assert r[-1]==0
    return r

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
    largest=0
    for k in range(1,K+h):
        r=spec(J,h,k,A*k+B if k<K else (A+1)*k-1)
        if min(r)<0:
            i=next(i for i,v in enumerate(r) if v<0)
            return ("negative",k,lo*k+bot+i),stats
        if k<K: stats["entries"]+=len(r)
        else:
            T.append(r)
            largest=max(largest,max(r))
    dtype=np.int64 if largest.bit_length()+h<=63 else object
    T=[np.array(r,dtype=dtype).reshape(A+1,K+i) for i,r in enumerate(T)]
    lines=np.stack([r[:,:K-1] for r in T])
    for j in range(h):
        if np.any(lines[0]<0):
            a,b=map(int,np.argwhere(lines[0]<0)[0])
            k=K+h+1
            return ("mixed line",k,(lo+a)*k+bot+b),stats
        if j<h-1: lines=lines[1:]-lines[:-1]
    stats["lines"]=(A+1)*(K-1)
    grid=np.zeros((h,h,A+1),dtype=dtype)
    for x in range(h):
        for y in range(h-x):
            grid[x,y]=T[x+y][:,K-1+x]
    for dx in range(h):
        r=grid[0,:h-dx]
        for dy in range(h-dx):
            if np.any(r[0]<0):
                a=int(np.flatnonzero(r[0]<0)[0])
                x,y=h+1,h+2
                k=K+x+y
                return ("mixed gap",k,(lo+a)*k+bot+K-1+x),stats
            if dy+dx<h-1: r=r[1:]-r[:-1]
        if dx<h-1: grid=grid[1:]-grid[:-1]
    stats["gaps"]=A+1
    return None,stats

def degree(n,widths,deadline):
    ps=sorted(parts(n,n))
    E={v:elem(tr(v)) for v in ps}
    bound={}
    for v in ps:
        assert E[v][v]==(1,)
        bound[v]=factorial(n)//prod(factorial(i) for i in tr(v))+sum(
             sum(w)*bound[u] for u,w in E[v].items() if u!=v)
    width=max(x.bit_length() for x in bound.values())+2
    base=1<<width
    pe={v:[(u,ev(w,base)) for u,w in E[v].items() if u!=v] for v in ps}
    total=Counter()
    for first in widths:
        tally=Counter()
        for l in ps:
            if l[0]!=first: continue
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
            targets=[v for v in ps if le(v,l) and v[0]<l[0]]
            C=moments(l,targets,width)
            for v in targets:
                row=C[v]
                for u,e in pe[v]:
                    for a,c in enumerate(C[u]): row[a]-=c*e
                if v==col:
                    aq=sum(comb(x,2) for x in l)
                    assert all(x==(a==aq) for a,x in enumerate(row))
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
                        print("inconclusive or negative",l,v,f,value,flush=True)
                        if value<0: raise ArithmeticError((l,v,f,value))
                if f: tally["unresolved"]+=1
                if (l,v) in [((5,4,3,2),(3,3,3,2,2,1)),((6,4,3,2),(4,3,3,2,2,1))]:
                    J,h,lo,bot=prepare(l,v,row,width,True)
                    k=29
                    r=spec(J,h,k,max(a*k+b for a,b,c in J))
                    supp=[i for i,c in enumerate(r) if c]
                    i,j=supp[0],supp[-1]
                    print("full polynomial",l,v,k,"support",lo*k+bot+i,lo*k+bot+j,
                          "holes",j-i+1-len(supp),"ends",r[i:i+3],r[j-2:j+1],
                          "maximum",max(r),flush=True)
            if monotonic()-start>deadline:
                print("partial width",n,first,"through",l,dict(tally),"earlier",dict(total),flush=True)
                return False
        total.update(tally)
        print(n,first,dict(tally),"elapsed",round(monotonic()-start,1),flush=True)
    print("ALL REQUESTED WIDTHS",n,widths,dict(total),flush=True)
    return True

if degree(14,range(1,15),276) and monotonic()-start<260:
    degree(15,range(1,16),282)
```
