```python
import itertools as I, math
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np

cat = {}
xs = [np.arange(1 << n,dtype=np.int32) for n in range(11)]
wt = [np.array([j.bit_count() for j in v.tolist()]) for v in xs]
def add(t,w):
    n=len(t).bit_length()-1
    a=np.array(t,dtype=np.int32)
    for i in range(n):
        b=a.reshape(-1,2,1<<i)
        b[:,1,:]-=b[:,0,:]
    nz=np.flatnonzero(a)
    if not len(nz): return
    d=int(max(wt[n][nz]))
    if not d: return
    def sums(idx,j):
        return tuple(np.bincount(wt[n][idx]-j,weights=a[idx],minlength=d+1-j).astype(int).tolist())
    H=sums(nz,0)
    D=[sums(idx,1) for i in range(n) if len(idx:=nz[(nz&(1<<i))!=0])]
    cat.setdefault((d,H,tuple(sorted(D))),w)
perms=[[sum(((x>>i)&1)<<pi[i] for i in range(4)) for x in range(16)] for pi in I.permutations(range(4))]
seen=set()
for t in range(65536):
    if t in seen: continue
    ones=[i for i in range(16) if (t>>i)&1]
    seen.update(sum(1<<p[i] for i in ones) for p in perms)
    add((t>>xs[4])&1,t)
base=[]
for j in range(1024):
    z=j&1
    B=[(j>>(1+3*i))&7 for i in range(3)]
    base.append(z^int(any(B[i]==7*(1-z) and B[(i+1)%3] not in (0,7) for i in range(3))))
base=np.array(base,dtype=np.int32)
triples=list(I.combinations_with_replacement(range(4),3))
for B in I.product(triples,repeat=3):
    if B!=min(B,B[1:]+B[:1],B[2:]+B[:2]): continue
    for z in range(4):
        pat=(z,)+sum(B,())
        n=sum(v>=2 for v in pat)
        j=np.full(1<<n,sum((v&1)<<i for i,v in enumerate(pat)),dtype=np.int32)
        k=0
        for i,v in enumerate(pat):
            if v>=2:
                j^=((xs[n]>>k)&1)<<i
                k+=1
        add(base[j],pat)

def trim(a):
    a=list(a)
    while a and not a[-1]: a.pop()
    return tuple(a)
def mul(a,b):
    if not a or not b: return ()
    s=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): s[i+j]+=x*y
    return tuple(s)
def sub(a,b):
    return trim(x-y for x,y in I.zip_longest(a,b,fillvalue=0))
def compdiff(g,h):
    a=()
    for v in reversed(g):
        b=mul(a,h) or (0,)
        a=trim((b[0]+v,)+b[1:])
    return sub(a,(0,1))
C=[[math.comb(n,i) for i in range(n+1)] for n in range(26)]
F=[math.factorial(n) for n in range(26)]
@lru_cache(maxsize=16384)
def bern(a):
    n=len(a)-1
    u=[v*F[j]*F[n-j]*(1<<(n-j)) for j,v in enumerate(a)]
    return tuple(sum(C[i][j]*u[j] for j in range(i+1)) for i in range(n+1))
def split(b):
    left,right=[],[]
    while b:
        h=len(b)-1
        left.append(b[0]<<h)
        right.append(b[-1]<<h)
        b=[v+w for v,w in zip(b,b[1:])]
    return left,right[::-1]
def maybe_pos(b,depth):
    if not b or max(b)<=0: return False
    if b[0]>0 or b[-1]>0 or depth==0: return True
    return any(maybe_pos(c,depth-1) for c in split(b))
def maybe_pass(k):
    d,H,D=k
    if len(D)<=d: return False
    target=tuple(d*v for v in mul(H,sub((1,),H)))
    terms=list(Counter(D).items())
    choices=[]
    for c,m in terms:
        b=bern(c)
        choices.append((m,) if min(b)>=0 else (-m,) if max(b)<=0 else (-m,m))
    for signs in I.product(*choices):
        v=tuple(sum(s*c[i] for s,(c,_) in zip(signs,terms)) for i in range(d))
        a=sub(mul((0,1,-1),mul(v,v)),target)
        if maybe_pos(bern(a),20): return True
    return False
byH,byG=defaultdict(list),defaultdict(list)
for k in cat:
    byG[trim(k[1])].append(k)
    if k[1][0]==0 and maybe_pass(k): byH[trim(k[1])].append(k)
print("catalog, normalized passers, h/g diagonals:",len(cat),sum(map(len,byH.values())),len(byH),len(byG),flush=True)

# Fixed-point outward rounding to bound every value at every point of the box.
M=1<<60
T=60*M*M
@lru_cache(maxsize=65536)
def rng(c,l,r):
    a=b=0
    for v in reversed(c):
        a=(v*M)+(a*(r if a<0 else l))//M
        b=(v*M)-((-b*(l if b<0 else r))//M)
    return a,b
@lru_cache(maxsize=65536)
def magnitude(c,l,r):
    a,b=rng(c,l,r)
    return max(-a,b)
def bound(ks,l,r):
    return max((60//d)*sum(magnitude(c,l,r) for c in D)**2 for d,H,D in ks)
@lru_cache(maxsize=8192)
def first(h,l,r):
    a,b=rng(h,l,r)
    a=max(a,0); b=min(b,M)
    assert a<=b
    u=bound(byH[h],l,r)
    return a,b,u,u*r*(M-r)<=T*min(a*(M-a),b*(M-b))

# Certify: on g(h(p))=p, either R_h<=1 or L_h² L_g²/(d_h d_g)<=2/3.
# Root boxes are half-open (l,r]; never discard a zero at r by sign alone.
counts=Counter()
stuck=[]
maxlevel=0
def check(h,g,b,l,r,lev):
    global maxlevel
    maxlevel=max(lev,maxlevel)
    if min(b)>=0 or max(b)<=0:
        if b[-1]:
            counts['no root']+=1
            return
        assert any(b)
        l=r
    a,e,u,bad=first(h,l,r)
    if bad:
        counts['first R <= 1']+=1
        return
    if 3*u*bound(byG[g],a,e)<=2*T*T:
        counts['gain <= 2/3']+=1
        return
    if l==r or lev>=48:
        stuck.append((h,g,l,r,lev))
        return
    bl,br=split(b); m=(l+r)//2
    check(h,g,bl,l,m,lev+1)
    check(h,g,br,m,r,lev+1)
for h in byH:
    for g in byG:
        a=compdiff(g,h)
        assert a  # No identity cycles among these diagonal pairs.
        check(h,g,bern(a),0,M//2,0)
print("terminal certificate counts",dict(counts),"max level",maxlevel,"unresolved",len(stuck))
print("first unresolved",stuck[:5])
```
