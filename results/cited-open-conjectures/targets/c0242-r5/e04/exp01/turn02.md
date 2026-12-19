```python
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from time import monotonic
import base64, zlib
import numpy as np
from sympy import primerange

n, m = 8199, 4099
old = zlib.decompress(base64.b85decode("c-qxhZ5zTM2*jiR|Cg<Ft!7hHgw;L!wmII86NtJH4v5GI4%jSp+KL&>yxu*FfLoc|V)0A$N5-44!&NAGIO-txRwX?}Egqa=^JLIT<zZTDq3=eS92U4s%e&01lOR%6XVFt>d5YUJ&Oxjc4}^^>d!fxKh08IX-pE-tdJhu)Qe^eYBxc;6GRzpYr0pQG(<4aT<$K@87kE~BW|dYtP#s4X-wrGCjrwHqr9*I=IFGD@n<D)O-n&CuAJnsIySQTC!&;Km!y1*d9~8cz_dD49S!9Lx8n#<MTRc{{va9JGtAlq9"))
assert sha256(old).hexdigest()=="9595ba5eafeb4b247a634dfa9811dab080b5192dcb88edca95a5316abd1d0b35"
opens=[k for k,v in enumerate(old) if v==255]
start=monotonic()
B=[1]
for k in range(m):
    B.append(-B[-1]*(n-k)//(k+1))
D=[b*k*(n-k)//(n*(n-1)) for k,b in enumerate(B)]
assert all(d*n*(n-1)==b*k*(n-k) for k,(b,d) in enumerate(zip(B,D)))

# Use the signed classes established by the first run; the earliest
# representative of a class is its only possible first nonzero index.
base=np.arange(m+1,dtype=np.int32)
bs=np.ones(m+1,np.int32)
base[list(range(39))+[911,1172,1822,2343,2733,3514,3644]+list(range(2731,2740))+list(range(4091,4100))]=-1
for k,r,s in [(2740,2730,-1),(2741,2729,-1),(685,684,1),(686,683,1),
              (1368,1367,1),(1369,1366,1),(2051,2050,1),(2052,2049,1),
              (3417,3416,1),(3418,3415,1)]:
    base[k],bs[k]=r,s
assert np.array_equal(base!=np.arange(m+1),np.frombuffer(old,dtype=np.uint8)==0)

def expand(x,cs):
    for c in cs:
        x=np.concatenate((x-c,x,x+c))
    return x

def digits(ids,d):
    out=np.empty((len(ids),d),np.int8)
    for j in range(d):
        out[:,j]=ids%3-1
        ids=ids//3
    return out

def join(P,C,p,work,cap):
    h0=P.shape[1]
    d=len(C)-h0
    size,_,h=min((max(len(P)*3**i,3**(d-i)),len(P)*3**i+3**(d-i),i) for i in range(d+1))
    if size>work:
        return None,("work",size)
    C=np.asarray(C,np.int64).reshape(-1,2)
    s=P@C[:h0]
    x=expand(s[:,0],C[h0:h0+h,0])
    y=expand(s[:,1],C[h0:h0+h,1])
    need=((-x)%p+p*((-y)%p)).astype(np.int32)
    z=np.zeros(1,np.int64)
    x=expand(z,C[h0+h:,0])
    y=expand(z,C[h0+h:,1])
    have=(x%p+p*(y%p)).astype(np.int32)
    del x,y
    # Exact presieve: a missing low-bit bucket cannot contain an equal key.
    mask=(1<<min(22,max(8,(2*len(have)).bit_length())))-1
    tab=np.zeros(mask+1,bool)
    tab[have&mask]=True
    ii=np.flatnonzero(tab[need&mask])
    order=np.argsort(have,kind="stable")
    keys=have[order]
    lo=np.searchsorted(keys,need[ii],"left")
    lens=np.searchsorted(keys,need[ii],"right")-lo
    total=int(lens.sum())
    if total>cap:
        return None,("matches",total)
    jj=order[np.repeat(lo-(np.cumsum(lens)-lens),lens)+np.arange(total)]
    ii=np.repeat(ii,lens)
    return np.column_stack((P[ii%len(P)],digits(ii//len(P),h),digits(jj,d-h))),None

# B and D are two exact necessary integer rows, even at primes dividing
# n(n-1). Pre-aggregate the first run's classes with integer arithmetic.
g=base>=0
idx=np.arange(m+1,dtype=np.int64)
rows=[]
for p in map(int,primerange(2,n+1)):
    bb=np.fromiter((b%p for b in B),np.int64,m+1)
    if n*(n-1)%p:
        dd=(bb*idx*(n-idx))%p
    else:
        dd=np.fromiter((d%p for d in D),np.int64,m+1)
    x=np.zeros(m+1,np.int64)
    y=x.copy()
    np.add.at(x,base[g],bb[g]*bs[g])
    np.add.at(y,base[g],dd[g]*bs[g])
    x%=p; y%=p
    ix=np.flatnonzero(x|y)
    if len(ix):
        rows.append((p,ix,x[ix],y[ix]))

@lru_cache(12000)
def implications(p,terms,fixed):
    v=[i for i,b,c in terms]
    P=np.ones((1,int(fixed)),np.int8)
    S,err=join(P,[(b,c) for i,b,c in terms],p,185000,20000)
    if err:
        return None
    if not len(S):
        return 0,()
    patterns={}
    rules=[]
    for j,i in enumerate(v):
        col=S[:,j]
        nz=np.flatnonzero(col)
        if not len(nz):
            rules.append((i,-1,0))
        else:
            s=int(col[nz[0]])
            key=(s*col).tobytes()
            if key in patterns:
                r,sg=patterns[key]
                rules.append((i,r,s*sg))
            else:
                patterns[key]=(i,s)
    return len(S),tuple(rules)

def aggregated(p,ix,b,c,R,S):
    agg={}
    for i,x,y in zip(ix,b,c):
        r=int(R[i])
        if r>=0:
            s=int(S[i])
            u,v=agg.get(r,(0,0))
            agg[r]=((u+s*int(x))%p,(v+s*int(y))%p)
    return tuple((r,*agg[r]) for r in sorted(agg) if agg[r]!=(0,0))

def run(t):
    R=base.copy()
    R[R<t]=-1
    S=bs.copy()
    near=[]
    for p,ix,x,y in rows:
        j=int(np.searchsorted(ix,t))
        if j==len(ix):
            continue
        if len(ix)-j<=70 or ix[-1]<=t+105:
            near.append((p,ix[j:],x[j:],y[j:]))
    near.sort(key=lambda row:(len(row[1]),row[0]))
    history=[]
    tried=set()
    while True:
        changed=False
        for p,ix,x,y in near:
            a=aggregated(p,ix,x,y,R,S)
            if not a or len(a)>21 or (p,a) in tried:
                continue
            tried.add((p,a))
            ans=implications(p,a,a[0][0]==t)
            if ans is None:
                continue
            count,rules=ans
            if not count:
                return ("sparse",p),history+[(p,0)]
            if rules:
                history.append((p,count,rules))
                sub=np.arange(m+2,dtype=np.int32)
                sg=np.ones(m+2,np.int32)
                sub[-1]=-1
                for i,r,s in rules:
                    sub[i],sg[i]=r,s
                S*=sg[R]
                R=sub[R]
                changed=True
        if not changed:
            break

    # Process every available fully supported row in increasing order of
    # its actual last surviving index, not just primes larger than n/2.
    strips=[]
    for p,ix,x,y in near:
        a=aggregated(p,ix,x,y,R,S)
        if a and a[-1][0]<=t+105:
            strips.append((a[-1][0],-p,a))
    strips.sort()
    full=np.flatnonzero(R==np.arange(m+1))
    full=full[full>=t]
    assert full[0]==t
    P=np.ones((1,1),np.int8)
    trace=[]
    for e,mp,a in strips:
        p=-mp
        V=full[:np.searchsorted(full,e,side="right")]
        cols=np.zeros((len(V),2),np.int64)
        ai=np.array(a,np.int64)
        cols[np.searchsorted(V,ai[:,0])]=ai[:,1:]
        Q,err=join(P,cols,p,1600000,350000)
        if err:
            return ("open",p,e,err),history+trace
        P=Q
        trace.append((p,e,len(P)))
        if not len(P):
            return ("join",p,e),history+trace
    return ("open","no further short strip"),history+trace

excluded=defaultdict(list)
remaining=[]
records=[]
for j,t in enumerate(opens):
    if monotonic()-start>257:
        remaining.extend((i,("clock",),[]) for i in opens[j:])
        break
    ans,trace=run(t)
    records.append((t,ans,trace))
    if ans[0]=="open":
        remaining.append((t,ans,trace[-3:]))
    else:
        excluded[ans].append(t)
print("new exclusions grouped by final obstruction:", sorted(excluded.items(),key=lambda x:x[1][0]))
print("remaining first indices:",[t for t,_,_ in remaining])
print("remaining diagnostics:",[(t,a,h[-3:]) for t,a,h in remaining])
print("exclusions/open:",len(opens)-len(remaining),len(remaining))
print("SHA256 of ordered per-t traces:",sha256(repr(records).encode()).hexdigest())
print("elapsed",round(monotonic()-start,2))
```
