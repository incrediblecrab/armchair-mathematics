```python
from collections import Counter
from functools import lru_cache
import numpy as np
from sympy import primerange

n, end = 8224, 4072
groups = [(231,238),(435,438),(831,833),(941,944),(1121,1121),(1277,1280),
          (1703,1710),(1803,1803),(2027,2027),(2243,2249),(2445,2448),
          (2601,2611),(3077,3078)]
T = [t for a,b in groups for t in range(a,b+1)]
assert len(T)==58
P = list(map(int,primerange(2,n+1)))

def row(d):
    v=[1]
    for i in range(1,end+1):
        v.append(-v[-1]*(d+1-i)//i)
    return v
B=row(n)
H=[0]+[-x for x in row(n-2)[:-1]]
C=row(n-3)

def luc(n,p):
    z,u=1,1
    while n:
        n,d=divmod(n,p)
        if d:
            z*=((1<<(u*(d+1)))-1)//((1<<u)-1)
        u*=p
    return z

def inds(a):
    while a:
        b=a&-a
        yield b.bit_length()-1
        a^=b

M=(1<<(end+1))-1
sb={p:luc(n,p)&M for p in P}
sh={p:(luc(n-2,p)<<1)&M for p in P}
ss={p:sb[p]|sh[p] for p in P}
sf={}
for p in P:
    x=luc(n-3,p)
    sf[p]=M&(x|(x<<1)|(x<<2)|(x<<3))

# D^n and the centrally shifted D^(n-2) are reflection invariant, hence
# impose two congruences on S_i = F(i)+F(n-i) in {0,1,2}.
@lru_cache(maxsize=6000)
def nonnegative_join(p,a):
    I=list(inds(a))
    def keys(J,sign):
        b=np.zeros(1,dtype=np.int32)
        h=b.copy()
        for i in J:
            x,y=sign*(B[i]%p),sign*(H[i]%p)
            b=np.concatenate((b,b+x,b+2*x))
            h=np.concatenate((h,h+y,h+2*y))
        return (b%p)*p+h%p
    k=len(I)//2
    l,r=keys(I[:k],1),keys(I[k:],-1)
    def matching(x,y):
        z=np.unique(y)
        j=np.searchsorted(z,x)
        return np.flatnonzero(z[np.minimum(j,len(z)-1)]==x)
    killed=0
    for J,w in ((I[:k],matching(l,r)),(I[k:],matching(r,l))):
        assert len(w)
        for i in J:
            if not np.any(w%3):
                killed|=1<<i
            w//=3
    return killed

one=sum(1<<(16*j) for j in range(4))
high=np.uint64(32768*one)
def add(a,b,p):
    v=a+b
    flag=((v+np.uint64((32768-p)*one))&high)>>np.uint64(15)
    return v-flag*np.uint64(p)

@lru_cache(maxsize=4000)
def bool_join(p,a):
    I=list(inds(a))
    def words(rev):
        v=np.zeros(1,dtype=np.uint64)
        for i in I:
            c=[C[i-j]%p if i>=j else 0 for j in range(4)]
            if rev: c.reverse()
            x=np.uint64(sum(z<<(16*j) for j,z in enumerate(c)))
            v=np.concatenate((v,add(v,x,p)))
        return v
    l,r=words(False),np.unique(words(True))
    j=np.searchsorted(r,l)
    good=np.flatnonzero(r[np.minimum(j,len(r)-1)]==l)
    assert len(good)
    # Right and left bit masks have the same possible union by reflection.
    used=int(np.bitwise_or.reduce(good))
    return sum(1<<i for j,i in enumerate(I) if not ((used>>j)&1))

# Detect exact nonnegative lifts even for broad, nearly constant rows.
# The vector is scaled by a unit modulo p; use only true support.
@lru_cache(maxsize=8000)
def positive(p,a,h):
    I=list(inds(a))
    if 2*len(I)>=p:
        return 0
    R=H if h else B
    c=Counter(R[i]%p for i in I)
    assert 0 not in c
    for v,_ in c.most_common(3):
        inv=pow(v,-1,p)
        if 2*sum(k*((z*inv)%p) for z,k in c.items())<p:
            return a
    return 0

def runs(S):
    out=[]
    for i in sorted(S):
        if out and out[-1][1]+1==i: out[-1]=(out[-1][0],i)
        else: out.append((i,i))
    return out

results=[]
details=[]
for t in T:
    u=t+1
    f=M&~((1<<u)-1)
    history=[]
    tried=set()
    while (f>>u)&1:
        opts=[]
        for p in P:
            for typ,s,cap in (('F',sf[p],18),('S',ss[p],19),
                              ('B',sb[p],125),('H',sh[p],125)):
                a=s&f
                if not a: continue
                d=a.bit_count()
                if d<=cap and (typ,p,a) not in tried:
                    opts.append((d,-p,typ,a))
        # Also test the wide piecewise constant H modulo 2741.
        if 2741 in sh and (a:=sh[2741]&f) and ('H',2741,a) not in tried:
            opts.append((a.bit_count(),-2741,'H',a))
        if not opts: break
        changed=False
        for d,np_,typ,a in sorted(opts):
            p=-np_
            tried.add((typ,p,a))
            if typ=='F': kill=bool_join(p,a)
            elif typ=='S': kill=nonnegative_join(p,a)
            else: kill=positive(p,a,typ=='H')
            if kill:
                f&=~kill
                history.append((typ,p,kill.bit_count()))
                changed=True
                break
        if not changed: break
    if not (f>>u)&1:
        details.append((t,history[-1]))
        continue
    choices=sorted(((s&f).bit_count(),-p) for p,s in sf.items() if (s>>u)&1)
    results.append((t,choices[0][0],-choices[0][1],f.bit_count()))
    if t in [a for a,b in groups]:
        print("branch",t,"extra forced-zero depth runs",
              runs(inds((M&~((1<<u)-1))^f)),"root sizes",choices[:2],flush=True)

print("eliminated",len(details),details)
print("remaining (t, root width, p, free depths)",results)
```
