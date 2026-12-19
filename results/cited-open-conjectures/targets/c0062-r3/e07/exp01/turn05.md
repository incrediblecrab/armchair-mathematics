```python
from functools import cache
from itertools import product, accumulate
from collections import Counter, defaultdict
from math import comb, factorial
import time
import numpy as np

start = time.monotonic()

@cache
def parts(n, cap=13):
    return ((),) if not n else tuple((x,)+v for x in range(min(n,cap),0,-1)
                                     for v in parts(n-x,x))

@cache
def dom(a,m):
    return all(x>=y for x,y in zip(accumulate(a+(0,)*len(m)), accumulate(m)))

def cuts(a,m):
    return [r for r in range(1,len(a)+1) if sum(a[:r])==sum(m[:r])]

leaves=set()
def reduce_pair(a,m):
    if not a: return
    rs=cuts(a,m)
    if len(a)==1 or not rs:
        leaves.add((a,m))
        return
    r=rs[0]; b=a[r-1]
    assert m[r-1]>=b
    reduce_pair(tuple(x-b for x in a[:r] if x>b),
                tuple(x-b for x in m[:r] if x>b))
    reduce_pair(a[r:],m[r:])

for a in parts(13):
    for m in parts(13):
        if dom(a,m) and (len(a)==1 or cuts(a,m)):
            reduce_pair(a,m)
print("Distinct leaves of the 1199 reductions, plus the 101 size-13 rows, by size:",
      sorted(Counter(sum(a) for a,m in leaves).items()), flush=True)

@cache
def cells(a):
    return {(i,j):(x-j-1,1+sum(y>j for y in a[i+1:]))
            for i,x in enumerate(a) for j in range(x)}

@cache
def strips(a,h):
    return tuple(tuple(x for x in u if x) for u in product(*(
        range(y,x+1) for x,y in zip(a,a[1:]+(0,)))) if sum(a)-sum(u)==h)

@cache
def factors(a,v):
    A,V=cells(a),cells(v)
    e=Counter(A.values()); e.subtract(V.values())
    new=A.keys()-V.keys()
    rows={i for i,j in new}; cols={j for i,j in new}
    hl=[]
    for s in V:
        if s[0] in rows and s[1] not in cols:
            x,y=A[s]; z,w=V[s]
            e[x,y]-=1; e[x+1,y-1]+=1
            e[z,w]+=1; e[z+1,w-1]-=1
            assert x>0
            if z==0: hl.append(w)
    assert not e[0,0]
    return tuple((x,y,p) for (x,y),p in e.items() if p),tuple(hl)

@cache
def H64(a,m):
    if not m: return int(not a)
    if not dom(a,m): return 0
    z=0
    for v in strips(a,m[-1]):
        h=H64(v,m[:-1])
        if h:
            for j in factors(a,v)[1]: h-=h<<(64*j)
            z+=h
    return z

def unpack(z,w):
    out=[]
    half=1<<(w-1); mask=2*half-1
    while z:
        d=((z+half)&mask)-half
        out.append(d); z=(z-d)>>w
    return out

@cache
def H(a,m):
    # At most 13! tableaux and at most 13 factors 1-t^j in each weight.
    assert factorial(13)*2**13 < 2**63
    return unpack(H64(a,m),64)

def safe(z):
    if z.dtype!=object and max(abs(int(z.min())),abs(int(z.max())))>=2**61:
        return z.astype(object)
    return z

def shifted(z,x,y,sgn):
    z=safe(z)
    dst=z[x:,y:]; src=z[:z.shape[0]-x,:z.shape[1]-y]
    if sgn<0: dst-=src
    else: dst+=src
    return z

@cache
def J(a,m):
    if not a: return np.ones((1,1),dtype=np.int64)
    Q=sum(x for x,y in cells(a).values())
    T=sum(y for x,y in cells(a).values())
    z=np.zeros((Q+1,T+1),dtype=np.int64)
    for v in strips(a,m[-1]):
        if not dom(v,m[:-1]): continue
        old=J(v,m[:-1])
        term=np.zeros(z.shape,dtype=old.dtype)
        term[:old.shape[0],:old.shape[1]]=old
        for x,y,p in factors(a,v)[0]:
            for j in range(abs(p)):
                u,w=x,y
                while u<=Q and w<=T:
                    term=shifted(term,u,w,-1 if p>0 else 1)
                    if p>0: break
                    u*=2; w*=2
        z=safe(z)+safe(term)
    return z

example=((4,2,2),(3,3,1,1))
requests=defaultdict(set)
for a,m in leaves|{example}: requests[a].add(m)
F={}
def pack(row,w):
    return sum(int(x)<<(w*j) for j,x in enumerate(row) if x)

for a,targets in requests.items():
    mids=[v for v in parts(sum(a)) if dom(a,v) and any(dom(v,m) for m in targets)]
    bounds={}
    for m in mids:
        bounds[m]=sum(abs(int(x)) for x in J(a,m).flat)+sum(
            vbound*sum(map(abs,H(v,m))) for v,vbound in bounds.items() if dom(v,m))
    w=max(bounds.values()).bit_length()+2
    row={}
    for m in mids:
        g=[pack(layer,w) for layer in J(a,m)]
        for v,h in row.items():
            if dom(v,m):
                b=pack(H(v,m),w)
                g=[x-b*y for x,y in zip(g,h)]
        row[m]=g
        if m in targets: F[a,m]=[unpack(x,w) for x in g]

def evaluate(f,k,d,n):
    return sum(x*comb(d-a*k-j+n-1,n-1)
               for a,row in enumerate(f) for j,x in enumerate(row)
               if x and a*k+j<=d)

z=[1]
for v in [2,2,2,9,7,4]:
    out=[0]*(len(z)+v-1)
    for j,x in enumerate(z):
        for h in range(v): out[j+h]+=x
    z=out
assert [evaluate(F[example],2,d,8) for d in range(35)]==[0]*4+z+[0]*(35-4-len(z))
print("Split example k=2: support, endpoint coefficients, middle coefficient:",
      (4,len(z)+3),(z[0],z[-1]),(14,z[10]),flush=True)

# Independent arbitrary-precision implementation. First verify F belongs to
# (q-1,t-1)^n, so every sampled exact polynomial division is justified and
# the ordinary (untruncated) binomial-layer sum vanishes identically.
outcomes=Counter(); failures=[]; totals=Counter()
for a,m in sorted(leaves,key=lambda u:(sum(u[0]),u)):
    f=F[a,m]; n=sum(a); p=n-1; Q=len(f)-1; T=max(map(len,f))-1
    L=max(0,T-n); K=L+2+p
    for j in range(n):
        col=[sum(x*comb(d,j) for d,x in enumerate(h) if x and d>=j) for h in f]
        for i in range(n-j):
            assert sum(x*comb(b,i) for b,x in enumerate(col) if x and b>=i)==0,(a,m,i,j)
    l1=sum(sum(map(abs,h)) for h in f)
    w=8*((((l1*comb(Q*K+T+p,p)).bit_length()+2)+7)//8)
    width=w//8; B=1<<w; half=B//2
    hf=[pack(h,w) for h in f]
    polys=[[]]
    for k in range(1,K+1):
        D=Q*k+L
        b,rem=divmod(sum(x<<(w*k*i) for i,x in enumerate(hf)),(1-B)**n)
        assert not rem
        bias=half*((1<<(w*(D+1)))-1)//(B-1)
        raw=(b+bias).to_bytes(width*(D+1),"little")
        vals=[int.from_bytes(raw[j:j+width],"little")-half for j in range(0,len(raw),width)]
        polys.append(vals)
        if k<=L:
            totals["small-k degrees"]+=len(vals)
            if min(vals)<0: raise ValueError(("Actual negative",a,m,k,vals.index(min(vals)),min(vals)))
    def diff(line):
        out=[]
        while line:
            out.append(line[0])
            line=[y-x for x,y in zip(line,line[1:])]
        return out
    fail=None
    for s in range(L+1):
        if polys[L+1][Q*(L+1)+s]<0: raise ValueError(("Negative exterior",a,m,s))
    for i in range(Q):
        for s in range(L+1):
            line=diff([polys[k][i*k+s] for k in range(L+1,L+2+p)])
            totals["lines"]+=1
            if min(line)<0:
                v=line.index(min(line)); k=L+1+v; d=i*k+s
                fail=("line",i,s,v,line[v],k,d,evaluate(f,k,d,n))
                break
        if fail: break
        grid=[diff([polys[L+2+u+v][i*(L+2+u+v)+L+1+u] for v in range(n-u)])
              for u in range(n)]
        totals["quadrants"]+=1
        for v in range(n):
            col=diff([row[v] for row in grid[:n-v]])
            if min(col)<0:
                u=col.index(min(col)); k=L+2+u+v; d=i*k+L+1+u
                fail=("quadrant",i,u,v,col[u],k,d,evaluate(f,k,d,n))
                break
        if fail: break
    if fail:
        failures.append((a,m,fail))
        if fail[-1]<0: raise ValueError(("Actual negative",a,m,fail))
    else: outcomes[n]+=1
print("Additional all-k certificates by size:",sorted(outcomes.items()),"total",sum(outcomes.values()))
print("Additional workload:",dict(totals),"Newton failures:",len(failures),failures[:3])
print("Elapsed seconds:",round(time.monotonic()-start,1))
```
