```python
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate
from math import comb, factorial, prod
from time import monotonic
import numpy as np

start = monotonic()
N = 15

@cache
def parts(n, cap):
    if not n:
        return ((),)
    return tuple((i,)+p for i in range(1,min(cap,n)+1) for p in parts(n-i,i))

@cache
def tr(p):
    return tuple(sum(x>=j for x in p) for j in range(1,max(p,default=0)+1))

@cache
def pref(p):
    return tuple(accumulate(p))

def core(l,v):
    return len(l)<len(v) and all(x<y for x,y in zip(pref(v)[:-1],pref(l)+(sum(l),)*len(v)))

def plus(p,q):
    r=list(p)+[0]*max(0,len(q)-len(p))
    for i,c in enumerate(q): r[i]+=c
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
def pieri(s,r):
    ans=[]
    for v in parts(sum(s)+r,sum(s)+r):
        if not len(s)<=len(v)<=len(s)+r: continue
        if any(x-y not in (0,1) for x,y in zip(v,s+(0,)*r)): continue
        vp,sp=tr(v)+(0,),tr(s)+(0,)*sum(v)
        z=(1,)
        for i in range(len(vp)-1):
            z=times(z,gauss(vp[i]-vp[i+1],vp[i]-sp[i]))
        ans.append((v,z))
    return ans

@cache
def elem(p):
    if not p: return {():(1,)}
    z={}
    for s,w in elem(p[:-1]).items():
        for v,h in pieri(s,p[-1]):
            z[v]=plus(z.get(v,()),times(w,h))
    return z

# Set a rigorous Kronecker radix using the absolute triangular-inversion
# bound on C=F/b_mu from HHL moments and elementary Hall--Littlewood Pieri.
Umax=Dmax=0
for n in (14,15):
    U,D={},{}
    for v in sorted(parts(n,n)):
        E=elem(tr(v))
        assert E[v]==(1,)
        U[v]=factorial(n)//prod(factorial(i) for i in tr(v))+sum(
             sum(w)*U[u] for u,w in E.items() if u!=v)
        D[v]=max([0]+[len(w)-1+D[u] for u,w in E.items() if u!=v])
        Umax=max(Umax,U[v]<<len(v))
        Dmax=max(Dmax,comb(n,2)+D[v]+sum(comb(m+1,2) for m in Counter(v).values()))
S=Dmax+1
W=8*((Umax.bit_length()+2+7)//8)
R=1<<W
print("exact packing: t=2^W, q=t^S; W,S =",W,S,flush=True)

@cache
def hook(l):
    return Counter(S*(z-1-j)+tr(l)[j]-i for i,z in enumerate(l) for j in range(z))

def ratio(l,s,v):
    # c_l/c_v times the generic Macdonald vertical-strip coefficient psi'_{v/s}.
    d=hook(l).copy()
    d.subtract(hook(v))
    added={i for i,x in enumerate(v) if i>=len(s) or s[i]!=x}
    cols={v[i]-1 for i in added}
    for i,z in enumerate(s):
        if i in added: continue
        for j in cols:
            if j>=z: continue
            a=z-1-j
            old,new=tr(s)[j]-i-1,tr(v)[j]-i-1
            d[S*a+new+1]+=1
            d[S*(a+1)+old]+=1
            d[S*a+old+1]-=1
            d[S*(a+1)+new]-=1
    return d

def powers(d):
    return [W*u for u,m in d.items() for _ in range(m)]

def apply(z,shifts):
    for h in shifts: z-=z<<h
    return z

def exactbin(z,h):
    # Exact division by 1-2^h. Invert modulo a power of two large enough
    # to recover the unsigned quotient, then verify the integer identity.
    if not z: return 0
    x=abs(z)
    bits=x.bit_length()-h+1
    assert bits>=1
    mask=(1<<bits)-1
    v=(-x)&mask
    s=h
    while s<bits:
        v=(v+(v<<s))&mask
        s*=2
    assert (v<<h)-v==x
    return v if z<0 else -v

@cache
def hall_shifts(pol):
    return tuple((W*i,c) for i,c in enumerate(pol) if c)

def hall_times(z,p):
    if p==(1,): return z
    return sum((z*c)<<i for i,c in hall_shifts(p))

def decode(z,l,v):
    aq=sum(comb(i,2) for i in l)
    unit=W*S//8
    buf=memoryview(abs(z).to_bytes((aq+1)*unit,"little"))
    sgn=1 if z>=0 else -1
    big=1<<(W*S)
    carry=0
    rows={}
    for a in range(aq+1):
        p=int.from_bytes(buf[a*unit:(a+1)*unit],"little")+carry
        carry=int(2*p>=big)
        p=sgn*(p-carry*big)
        if not p: continue
        vals=[]
        while p:
            x=((p+R//2)&(R-1))-R//2
            vals.append(x)
            p=(p-x)>>W
        assert len(vals)<=S
        for m in Counter(v).values():
            for j in range(1,m+1):
                for i in range(j,len(vals)):
                    vals[i]+=vals[i-j]
                assert len(vals)>j and not any(vals[-j:])
                del vals[-j:]
        rows[a]=vals
    assert not carry
    return rows

def prepare(l,v,C,full=False):
    lo=min(C)
    bot=min(next(i for i,c in enumerate(p) if c) for p in C.values())
    rows={a-lo:p[bot:] for a,p in C.items()}
    if full:
        for m in Counter(v).values():
            for j in range(2,m+1):
                rows={a:list(times(p,(1,)*j)) for a,p in rows.items()}
    h=sum(l)-len(v)
    while h and all(sum(p)==0 for p in rows.values()):
        rows={a:list(accumulate(p))[:-1] for a,p in rows.items()}
        h-=1
    return [(a,b,c) for a,p in rows.items() for b,c in enumerate(p) if c],h,lo,bot

def spec(J,h,k,top):
    r=[0]*(top+1)
    for a,b,c in J: r[a*k+b]+=c
    for _ in range(h):
        r=list(accumulate(r))
        assert r[-1]==0
    return r

def at(prep,k,d):
    J,h,lo,bot=prep
    d-=lo*k+bot
    if not h: return sum(c for a,b,c in J if a*k+b==d)
    return sum(c*comb(d-a*k-b+h-1,h-1) for a,b,c in J if a*k+b<=d)

def check(prep,extra):
    J,h,lo,bot=prep
    stats=Counter()
    if not h:
        if all(c>=0 for a,b,c in J):
            stats["bivariate"]=1
            return None,stats
        p=Counter()
        for a,b,c in J: p[a,b]+=c; p[a,b+1]-=c
        J,h=[(a,b,c) for (a,b),c in p.items() if c],1
    A=max(a for a,b,c in J)
    B=max(b for a,b,c in J)
    K=B+1+extra*h
    T=[]
    largest=0
    for k in range(1,K+h):
        r=spec(J,h,k,A*k+B if k<K else (A+1)*k-1)
        if min(r)<0:
            i=next(i for i,c in enumerate(r) if c<0)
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
    g=np.zeros((h,h,A+1),dtype=dtype)
    for x in range(h):
        for y in range(h-x):
            g[x,y]=T[x+y][:,K-1+x]
    for dx in range(h):
        r=g[0,:h-dx]
        for dy in range(h-dx):
            if np.any(r[0]<0):
                a=int(np.flatnonzero(r[0]<0)[0])
                x,y=h+1,h+2
                k=K+x+y
                return ("mixed gap",k,(lo+a)*k+bot+K-1+x),stats
            if dy+dx<h-1: r=r[1:]-r[:-1]
        if dx<h-1: g=g[1:]-g[:-1]
    stats["gaps"]=A+1
    return None,stats

def problem(l):
    r=l.count(l[0])
    s=tuple(x for x in tuple(x-1 for x in l[:r])+l[r:] if x)
    deps=[v for v,_ in pieri(s,r) if v!=l]
    assert all(v<l for v in deps)
    return s,r,deps

order=[l for n in range(1,N+1) for l in sorted(parts(n,n)) if n==1 or len(l)>1]
last={}
for pos,l in enumerate(order):
    s,r,ds=problem(l)
    for v in ds+[s]: last[v]=pos
release=defaultdict(list)
for v,i in last.items(): release[i].append(v)

rows={():{():1}}
stats=defaultdict(Counter)
unresolved=[]
def progress(n,first,l):
    print("degree,width,through",n,first,l,"cumulative",dict(stats[n]),
          "seconds",round(monotonic()-start,1),flush=True)

for pos,l in enumerate(order):
    n=sum(l)
    s,r,ds=problem(l)
    top=hook(l).copy()
    top.subtract(hook(s))
    weights=[top]+[ratio(l,s,v) for v in ds]
    den=Counter()
    for w in weights:
        for u,m in w.items():
            if m<0: den[u]=max(den[u],-m)
    den_shifts=powers(den)
    num_shifts=[powers(w+den) for w in weights]
    ans={}
    for u,z in rows[s].items():
        for v,p in pieri(u,r):
            ans[v]=ans.get(v,0)+hall_times(z,p)
    for v,z in ans.items(): ans[v]=apply(z,num_shifts[0])
    for eta,sh in zip(ds,num_shifts[1:]):
        for v,z in rows[eta].items():
            ans[v]=ans.get(v,0)-apply(z,sh)
    for v,z in ans.items():
        for h in den_shifts: z=exactbin(z,h)
        ans[v]=z
    aq=sum(comb(x,2) for x in l)
    col=(1,)*n
    assert ans[l]==apply(1,powers(hook(l)))
    assert ans[col]==apply(1<<(W*S*aq),[W*j for j in range(1,n+1)])
    if l in last: rows[l]=ans
    for v in release[pos]: del rows[v]

    if l==(6,3,2,1,1):
        v=(5,4,1,1,1,1)
        z=(1<<(2*W*S))+((1+R)<<(3*W*S))
        fac=[(0,1)]*2+[(1,1)]+[(0,i) for i in range(1,5)]+[
            (5,5),(4,3),(3,2),(2,4),(1,2),(0,1)]
        assert ans[v]==apply(z,[W*(S*a+b) for a,b in fac])
        print("generic Pieri split control passed",flush=True)
    if l==(5,4,3,2):
        v=(3,3,3,2,2,1)
        prep=prepare(l,v,decode(ans[v],l,v),True)
        assert [at(prep,29,d) for d in (87,88,89,606,607,608)]==[1,11,64,90,13,1]
        print("independent degree-14 HHL endpoint check passed",flush=True)

    requested = n==15 or (n==14 and l in ((12,2),(13,1)))
    if requested:
        for v in sorted(parts(n,n)):
            if not core(l,v): continue
            if v==col:
                stats[n]["column"]+=1
                continue
            C=decode(ans[v],l,v)
            for full,extra in ((False,0),(True,0),(True,2)):
                prep=prepare(l,v,C,full)
                f,sub=check(prep,extra)
                if f is None:
                    stats[n].update(sub)
                    stats[n]["certified"]+=1
                    stats[n]["needed_full"]+=int(full)
                    break
                if full:
                    value=at(prep,*f[-2:])
                    if value<0:
                        print("NEGATIVE, direct Macdonald/HL Pieri",l,v,f,value,flush=True)
                        raise ArithmeticError
            if f:
                unresolved.append((l,v,f,at(prepare(l,v,C,True),*f[-2:])))
                print("UNRESOLVED",unresolved[-1],flush=True)
            if (l,v)==((6,4,3,2),(4,3,3,2,2,1)):
                J,h,lo,bot=prepare(l,v,C,True)
                k=29
                vals=spec(J,h,k,max(a*k+b for a,b,c in J))
                supp=[i for i,c in enumerate(vals) if c]
                i,j=supp[0],supp[-1]
                print("witness",l,v,k,"support",lo*k+bot+i,lo*k+bot+j,
                      "holes",j-i+1-len(supp),"ends",vals[i:i+3],vals[j-2:j+1],
                      "peak",max(vals),flush=True)
    enddegree=pos+1==len(order) or sum(order[pos+1])!=n
    endwidth=enddegree or order[pos+1][0]!=l[0]
    if (enddegree and n>=10) or (n==15 and endwidth) or (n==14 and requested):
        progress(n,l[0],l)
    if monotonic()-start>282:
        print("PARTIAL STOP",l,"unresolved",unresolved[:5],flush=True)
        break
else:
    for n in (14,15):
        print("complete requested nonrow sources",n,dict(stats[n]),
              "one-row cores",len(parts(n,n))-1,flush=True)
    print("unresolved",unresolved,flush=True)
```
