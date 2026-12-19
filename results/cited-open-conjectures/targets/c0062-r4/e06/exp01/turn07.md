```python
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import accumulate
from math import comb, factorial, lcm, prod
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

def plus(p,q):
    r=list(p)+[0]*max(0,len(q)-len(p))
    for j,c in enumerate(q): r[j]+=c
    return tuple(r)

def times(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,c in enumerate(p):
        for j,d in enumerate(q): r[i+j]+=c*d
    return tuple(r)

@cache
def gauss(n,r):
    assert 0<=r<=n
    return (1,) if r in (0,n) else plus(gauss(n-1,r),(0,)*(n-r)+gauss(n-1,r-1))

@cache
def strip(p,r):
    ans=[]
    for h in parts(sum(p)+r,sum(p)+r):
        if not len(p)<=len(h)<=len(p)+r: continue
        if any(x-y not in (0,1) for x,y in zip(h,p+(0,)*r)): continue
        hp,pp=tr(h)+(0,),tr(p)+(0,)*sum(h)
        pol=(1,)
        for i in range(len(hp)-1):
            pol=times(pol,gauss(hp[i]-hp[i+1],hp[i]-pp[i]))
        ans.append((h,pol))
    return ans

@cache
def elem(p):
    if not p: return {():(1,)}
    z={}
    for s,w in elem(p[:-1]).items():
        for v,h in strip(s,p[-1]): z[v]=plus(z.get(v,()),times(h,w))
    return z

def ev(p,B):
    a=0
    for v in reversed(p): a=a*B+v
    return a

@cache
def numeric_strip(p,r):
    return [(v,ev(e,2)) for v,e in strip(p,r)]

# Independent exact conversion at (q,t)=(3,2) on every dominance interval.
# Normalized integral hooks here are the positive integers 3^arm 2^(leg+1)-1.
@cache
def cell(l,i,j):
    return 3**(l[i]-j-1)*2**(tr(l)[j]-i)-1

@cache
def hook(l):
    return prod(cell(l,i,j) for i,x in enumerate(l) for j in range(x))

def generics(s,v):
    added={i for i,x in enumerate(v) if i>=len(s) or s[i]!=x}
    cols={v[i]-1 for i in added}
    psi=Fraction(1)
    for i,z in enumerate(s):
        if i in added: continue
        for j in cols:
            if j>=z: continue
            a=z-j-1
            g,h=tr(s)[j]-i-1,tr(v)[j]-i-1
            psi*=Fraction((3**a*2**(h+1)-1)*(3**(a+1)*2**g-1),
                          (3**a*2**(g+1)-1)*(3**(a+1)*2**h-1))
    return psi

def blocks(l,v):
    if len(l)>len(v): return None
    a=l+(0,)*(len(v)-len(l))
    ends=[]
    d=0
    for i,(x,y) in enumerate(zip(a,v),1):
        d+=x-y
        if d<0: return None
        if d==0: ends.append(i)
    assert d==0
    beg=0
    removed=1
    subs=[]
    for end in ends:
        c=a[end-1]
        assert v[end-1]>=c
        subs.append((tuple(x-c for x in a[beg:end] if x>c),
                     tuple(y-c for y in v[beg:end] if y>c)))
        removed*=prod(cell(l,i,j) for i in range(beg,end) for j in range(c))
        beg=end
    return subs,removed

H={():{():1}}
grand=Counter()
for n in range(1,16):
    ps=sorted(parts(n,n))
    counts=Counter()
    for l in ps:
        r=l.count(l[0])
        s=tuple(x-1 for x in l[:r] if x>1)+l[r:]
        first=Counter()
        for u,z in H[s].items():
            for v,w in numeric_strip(u,r): first[v]+=w*z
        weights=[(Fraction(hook(l),hook(s)),first)]
        for eta,_ in strip(s,r):
            if eta!=l:
                assert eta<l
                weights.append((-generics(s,eta)*Fraction(hook(l),hook(eta)),H[eta]))
            else: assert generics(s,l)==1
        den=lcm(*(f.denominator for f,_ in weights))
        z=Counter()
        for f,d in weights:
            m=int(den*f)
            for v,c in d.items(): z[v]+=m*c
        assert all(x%den==0 for x in z.values())
        H[l]={v:x//den for v,x in z.items() if x}
        assert H[l][l]==hook(l)
        assert H[l][(1,)*n]==3**sum(comb(x,2) for x in l)*prod(2**j-1 for j in range(1,n+1))
        for v in ps:
            decomp=blocks(l,v)
            if decomp is None:
                assert H[l].get(v,0)==0
                continue
            subs,removed=decomp
            counts["dominated"]+=1
            if subs==[(l,v)]:
                counts["core"]+=1
            else:
                counts["reduced"]+=1
                assert all(sum(a)<n for a,b in subs)
                assert H[l].get(v,0)==removed*prod(H[a].get(b,0) for a,b in subs),(l,v,subs)
    grand.update(counts)
    print("basis conversion / hook factorization",n,dict(counts),flush=True)
print("totals",dict(grand),"seconds",round(monotonic()-start,2),flush=True)

# Close the single-row cases in the top three degrees by an independent
# all-k computation, without relying on the general row positivity claim.
# At X=1/(1-q), elementary Pieri gives E*C=(q;q)_n e_{v'}[X],
# where C_v=(q;q)_n P_v[X;t] and F_{(n),v}=b_v C_v.
def unpack(x,w):
    half=1<<(w-1)
    p=[]
    while x:
        c=((x+half)&(2*half-1))-half
        p.append(c)
        x=(x-c)>>w
    return p

def prepare(n,v,C,full):
    lo=min(C)
    bot=min(next(i for i,c in enumerate(p) if c) for p in C.values())
    rows={a-lo:p[bot:] for a,p in C.items()}
    if full:
        for m in Counter(v).values():
            for j in range(2,m+1):
                rows={a:list(times(p,(1,)*j)) for a,p in rows.items()}
    h=n-len(v)
    while h and all(sum(p)==0 for p in rows.values()):
        rows={a:list(accumulate(p))[:-1] for a,p in rows.items()}
        h-=1
    return [(a,b,c) for a,p in rows.items() for b,c in enumerate(p) if c],h,lo,bot

def cert(prep,extra):
    J,h,lo,bot=prep
    if not h:
        if all(c>=0 for a,b,c in J): return None,Counter(bivariate=1)
        p=Counter()
        for a,b,c in J: p[a,b]+=c; p[a,b+1]-=c
        J,h=[(a,b,c) for (a,b),c in p.items() if c],1
    A=max(a for a,b,c in J)
    B=max(b for a,b,c in J)
    K=B+1+extra*h
    entries=0
    T=[]
    largest=0
    for k in range(1,K+h):
        r=[0]*((A*k+B+1) if k<K else (A+1)*k)
        for a,b,c in J: r[a*k+b]+=c
        for _ in range(h):
            r=list(accumulate(r))
            assert r[-1]==0
        if min(r)<0:
            i=next(i for i,c in enumerate(r) if c<0)
            return (k,i+lo*k+bot),None
        if k<K: entries+=len(r)
        else:
            T.append(r)
            largest=max(largest,max(r))
    dtype=np.int64 if largest.bit_length()+h<=63 else object
    T=[np.array(r,dtype=dtype).reshape(A+1,K+i) for i,r in enumerate(T)]
    lines=np.stack([r[:,:K-1] for r in T])
    for j in range(h):
        if np.any(lines[0]<0):
            a,b=map(int,np.argwhere(lines[0]<0)[0]); k=K+h
            return (k,(a+lo)*k+bot+b),None
        if j<h-1: lines=lines[1:]-lines[:-1]
    g=np.zeros((h,h,A+1),dtype=dtype)
    for x in range(h):
        for y in range(h-x): g[x,y]=T[x+y][:,K-1+x]
    for dx in range(h):
        r=g[0,:h-dx]
        for dy in range(h-dx):
            if np.any(r[0]<0):
                a=int(np.flatnonzero(r[0]<0)[0]); x=y=h; k=K+x+y
                return (k,(lo+a)*k+bot+K-1+x),None
            if dx+dy<h-1: r=r[1:]-r[:-1]
        if dx<h-1: g=g[1:]-g[:-1]
    return None,Counter(entries=entries,lines=(A+1)*(K-1),gaps=A+1)

for n in (13,14,15):
    ps=sorted(parts(n,n))
    bound={}
    for v in ps:
        bound[v]=factorial(n)//prod(factorial(i) for i in tr(v))+sum(
            sum(p)*bound[u] for u,p in elem(tr(v)).items() if u!=v)
    width=max(x.bit_length() for x in bound.values())+2
    base=1<<width
    M={}
    tally=Counter()
    for v in ps:
        p=(1,); m=0
        for r in tr(v):
            p=times(p,gauss(m+r,r)); m+=r
        a=sum(comb(r,2) for r in tr(v))
        row=[0]*a+list(p)
        row.extend([0]*(comb(n,2)+1-len(row)))
        for u,e in elem(tr(v)).items():
            if u==v: continue
            w=ev(e,base)
            for i,z in enumerate(M[u]): row[i]-=z*w
        M[v]=row
        C={a:unpack(x,width) for a,x in enumerate(row) if x}
        bmu=prod(1-2**j for m in Counter(v).values() for j in range(1,m+1))
        assert (-1)**n*bmu*sum(3**a*ev(p,2) for a,p in C.items())==H[(n,)][v]
        if v==(n,): continue
        for full,extra in ((False,0),(True,0),(True,2)):
            f,st=cert(prepare(n,v,C,full),extra)
            if f is None:
                tally.update(st)
                tally["certified"]+=1
                tally["needed_full"]+=int(full)
                break
            J,h,lo,bot=prepare(n,v,C,True)
            k,d=f; d-=lo*k+bot
            value=(sum(c*comb(d-a*k-b+h-1,h-1) for a,b,c in J if a*k+b<=d) if h
                   else sum(c for a,b,c in J if a*k+b==d))
            print("full value at inconclusive sample",(n,),v,f,value,flush=True)
            assert value>=0
        assert f is None
    print("one-row all-k certificates",n,dict(tally),"seconds",round(monotonic()-start,2),flush=True)
```
