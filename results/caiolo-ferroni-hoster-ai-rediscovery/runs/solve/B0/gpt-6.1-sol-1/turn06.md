```python
# Denser binary, graphic, cographic, and truncated examples.
import math, random, time
from collections import Counter
import numpy as np
import sympy as sp

start=time.time()
random.seed(8722301)
x=sp.Symbol("x")

def add(a,b,c=1):
    a=a[:]+[0]*max(0,len(b)-len(a))
    for j,v in enumerate(b): a[j]+=c*int(v)
    return a

def conv_interval(a,d):
    out=[0]*(len(a)+d-1)
    for i,c in enumerate(a):
        for j in range(d): out[i+j]+=int(c)
    return out

def gamma(h):
    assert h==h[::-1],h
    rem=h[:]; d=len(h)-1; g=[]
    for i in range(d//2+1):
        c=rem[i]; g.append(c)
        for j in range(d-2*i+1):
            rem[i+j]-=c*math.comb(d-2*i,j)
    assert not any(rem)
    return g

def check(h,label):
    g=gamma(h)
    assert min(g)>=0,(label,h,g)
    if len(g)<3:return None
    scale=(math.log(g[0])-math.log(g[-1]))/(len(g)-1) if g[-1] else 0
    logs=[math.log(c)+i*scale if c else -math.inf for i,c in enumerate(g)]
    m=max(logs)
    roots=np.polynomial.polynomial.polyroots([math.exp(v-m) for v in logs])
    if any(abs(z.imag)>1e-5*max(1,abs(z.real)) for z in roots):
        p=sp.Poly.from_list(g[::-1],x).sqf_part()
        nr=p.count_roots(-sp.oo,0)
        if nr<p.degree():
            print("EXACT FAILURE",label,"H",h,"gamma",g,
                  "certificate",(p.degree(),nr),flush=True)
            return label,h,g
    return None

def flats_binary(vs,limit=15000):
    level=[(0,())]; seen={0}; flats=[]
    while level:
        nxt=[]
        for mask,basis in level:
            flats.append((mask,len(basis)))
            if len(flats)>limit:return None
            groups={}
            for i,v in enumerate(vs):
                if mask>>i&1:continue
                w=v
                for b in basis:w=min(w,w^b)
                groups[w]=groups.get(w,0)|(1<<i)
            for w,added in groups.items():
                nm=mask|added
                if nm not in seen:
                    seen.add(nm)
                    nxt.append((nm,tuple(sorted(basis+(w,),reverse=True))))
        level=nxt
    return flats

def dual(vs):
    n=len(vs); r=max(vs).bit_length()
    rows=[sum(((v>>j)&1)<<i for i,v in enumerate(vs)) for j in range(r)]
    k=0;pivs=[]
    for i in range(n):
        pos=next((j for j in range(k,r) if rows[j]>>i&1),None)
        if pos is None:continue
        rows[k],rows[pos]=rows[pos],rows[k]
        for j in range(r):
            if j!=k and rows[j]>>i&1:rows[j]^=rows[k]
        pivs.append(i);k+=1
        if k==r:break
    non=[i for i in range(n) if i not in pivs]
    result=[0]*n
    for j,i in enumerate(non):result[i]=1<<j
    for j,i in enumerate(pivs):
        result[i]=sum(((rows[j]>>v)&1)<<l for l,v in enumerate(non))
    return sorted(set(result)-{0})

def all_truncations(flats,label):
    ranks=np.array([k for m,k in flats],dtype=np.int16)
    masks=np.array([m for m,k in flats],dtype=np.uint64)
    r=int(ranks[-1]); N=len(flats)
    F=np.zeros((N,r+1),dtype=np.int64)
    F[0,0]=1
    sums=[[1]]
    for k in range(1,r):
        ids=np.flatnonzero(ranks==k)
        stop=int(ids[0]) if len(ids) else N
        lowm=masks[:stop]; lowr=ranks[:stop]
        for idx in ids:
            take=np.flatnonzero((lowm & masks[idx])==lowm)
            f=[0]*(k+1)
            for j in range(k):
                inds=take[lowr[take]==j]
                if not len(inds):continue
                p=F[inds,:j+1].sum(axis=0).tolist()
                f=add(f,conv_interval(p,k-j+1),-(-1)**(k-j))
            assert min(f)>=0 and max(f)<2**62,(label,k,"overflow risk")
            F[idx,:k+1]=f
        s=F[ids,:k+1].sum(axis=0).tolist()
        assert min(s)>=0 and max(s)<2**62
        sums.append(s)
    for t in range(5,r+1):
        h=[0]*t
        for j in range(t):
            h=add(h,conv_interval(sums[j],t-j),-(-1)**(t-j))
        found=check(h,(label,"truncate to",t))
        if found:return found
    return None

counts=Counter(); found=None; maxflats=0
while time.time()-start<230 and found is None:
    mode=random.choice(["binary","graphic","cographic","spike"])
    if mode=="binary":
        r=random.randint(5,9)
        n=random.randint(r+4,min(32,2**r-1))
        vs=[1<<i for i in range(r)]
        vs+=random.sample([v for v in range(1,2**r) if v&(v-1)],n-r)
    elif mode=="spike":
        r=random.randint(5,10); tip=(1<<r)-1
        vs=[1<<i for i in range(r)]+[tip^(1<<i) for i in range(r)]
        if random.random()<.5:vs.append(tip)
        random.shuffle(vs)
        vs=vs[:random.randint(r+4,len(vs))]
    else:
        vertices=random.randint(6,11)
        pairs=[(i,j) for i in range(vertices) for j in range(i)]
        edges=random.sample(pairs,random.randint(vertices+3,min(len(pairs),vertices+10)))
        vs=[((1<<i)^(1<<j))&((1<<(vertices-1))-1) for i,j in edges]
        vs=dual(vs) if mode=="cographic" else sorted(set(vs)-{0})
    fs=flats_binary(vs)
    if fs is None:
        counts["too_many_flats"]+=1
        continue
    maxflats=max(maxflats,len(fs))
    found=all_truncations(fs,(mode,vs))
    counts[mode]+=1
print("COUNTS",dict(counts),"max flats",maxflats,
      "seconds",round(time.time()-start,2))
print("FOUND",found)
```
