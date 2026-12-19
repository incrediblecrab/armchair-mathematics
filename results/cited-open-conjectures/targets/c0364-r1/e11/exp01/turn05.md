```python
from itertools import combinations, product
from functools import cache
from collections import defaultdict, Counter
from math import gcd, lcm
from fractions import Fraction
from hashlib import sha256
import base64, json, zlib
import numpy as np
from scipy.optimize import linprog

@cache
def blocks(m,n):
    e=[0]+[i+1 for i in range(n-1) if m>>i&1]+[n]
    return tuple(y-x for x,y in zip(e,e[1:]))

@cache
def cost(m,n):
    return sum(k*(k-1)//2 for k in blocks(m,n))

@cache
def lr1(a,b,c):
    if any(x>y for x,y in zip(a,c)) or sum(a)+sum(b)!=sum(c): return False
    cells=[(i,j) for i in range(len(a)) for j in range(c[i]-1,a[i]-1,-1)]
    f={}; used=[0]*len(b)
    def visit(k):
        if k==len(cells): return 1
        i,j=cells[k]; ans=0
        for t in range(f.get((i-1,j),-1)+1,min(i,f.get((i,j+1),len(b)-1))+1):
            if used[t]==b[t] or (t and used[t]>=used[t-1]): continue
            used[t]+=1; f[i,j]=t
            ans+=visit(k+1)
            del f[i,j]; used[t]-=1
            if ans>=2: break
        return ans
    return visit(0)==1

@cache
def horn(n):
    H=set()
    for r in range(1,n):
        S=list(combinations(range(n),r))
        shape={s:tuple(s[j]-j for j in reversed(range(r))) for s in S}
        mask={s:sum(1<<j for j in s) for s in S}
        by=defaultdict(list)
        for s in S: by[sum(shape[s])].append(s)
        for i,j in product(S,repeat=2):
            for k in by[sum(shape[i])+sum(shape[j])]:
                if lr1(shape[i],shape[j],shape[k]): H.add((mask[i],mask[j],mask[k]))
    return H

@cache
def labels(m,n):
    return tuple(16**j for j,b in enumerate(blocks(m,n)) for _ in range(b))

@cache
def subsets(row):
    d=defaultdict(list)
    for m in range(1,(1<<len(row))-1):
        d[sum(x for j,x in enumerate(row) if m>>j&1)].append(m)
    return dict(d)

@cache
def identities(ms,idx):
    sizes=tuple(blocks(m,7) for m in ms)
    if idx is None:
        den=gcd(*(v for s in sizes for v in s))
        return tuple(tuple(sum((t*v//den)*16**j for j,v in enumerate(s)) for s in sizes)
                     for t in range(den+1))
    w=tuple(next(j for j in range(len(s)) if sum(s[:j+1])>i) for s,i in zip(sizes,idx))
    den=min(v for s,h in zip(sizes,w) for j,v in enumerate(s) if j!=h)
    T=sizes[0][w[0]]; out=[]
    for k,ell in product(range(den+1),range(T+1)):
        beta=ell*den-k*T
        q=[[k*v+beta*(j==h) for j,v in enumerate(s)] for s,h in zip(sizes,w)]
        if all(0<=x<=den*v and x%den==0 for s,qs in zip(sizes,q) for v,x in zip(s,qs)):
            out.append(tuple(sum((x//den)*16**j for j,x in enumerate(qs)) for qs in q))
    return tuple(out)

def tight(rows,ids,skip=None):
    H=horn(len(rows[0])); maps=tuple(map(subsets,rows))
    for q in ids:
        for h in product(*(d.get(s,()) for d,s in zip(maps,q))):
            if h!=skip and h in H: return h

def gaps(row):
    return sum(1<<i for i in range(len(row)-1) if row[i]!=row[i+1])

@cache
def primitive(ms,n):
    V=[(i,j,n-i-j) for i in range(n+1) for j in range(n+1-i)]
    ix={v:i for i,v in enumerate(V)}; par=list(range(len(V)))
    def find(i):
        while par[i]!=i: par[i]=par[par[i]]; i=par[i]
        return i
    def union(i,j): par[find(i)]=find(j)
    for i,v in enumerate(V):
        if 0 in v: union(0,i)
    for m,(a,b,c) in zip(ms,((0,1,2),(1,2,0),(0,2,1))):
        s=0
        for L in blocks(m,n):
            for t in range(1,L):
                for j in range(s,s+L-t):
                    v=[0]*3
                    v[a]=n-j-t; v[b]=j; v[c]=t
                    i=ix[tuple(v)]; v[a]-=1; v[b]+=1
                    union(i,ix[tuple(v)])
            s+=L
    return max(0,(n-1)*(n-2)//2-sum(cost(m,n) for m in ms)),len({find(i) for i in par})-1

@cache
def child(rows,ids):
    n=len(rows[0])
    if n<=2: return (0,0)
    h=tight(rows,ids)
    if h is None: return primitive(tuple(map(gaps,rows)),n)
    D=[child(tuple(tuple(x for j,x in enumerate(row) if (m>>j&1)==v)
                   for row,m in zip(rows,h)),ids) for v in (0,1)]
    return tuple(map(sum,zip(*D)))

def shift(a,p,u):
    v=(a>>1)|((1<<p) if p<6 else 0)
    return v&~(1<<(p-1)) if p and u else v

@cache
def bounds(ms,idx):
    rows=tuple(labels(m,7) for m in ms); ids=identities(ms,idx)
    skip=None if idx is None else tuple(127^(1<<i) for i in idx)
    if tight(rows,ids,skip) is not None: return None
    if idx is None: return primitive(ms,7)
    return child(tuple(row[:i]+row[i+1:] for row,i in zip(rows,idx)),ids)

@cache
def opts(p,b,c):
    x=p+1
    return (0,)+tuple(y for y in range(8-x,8) if
                      (y==7 or b>>y&1) and c>>(x+y-8)&1)

def remaining():
    good=[m for m in range(128) if cost(m,8)<=9]
    for a in good:
        ps=tuple(p for p in range(7) if a>>p&1)
        if not 2<=len(ps)<=3: continue
        flags=tuple(sum(v<<p for v,p in zip(f,ps)) for f in
                    product(*[(0,1) if p else (0,) for p in ps]))
        wanted=((0,0,0),) if len(ps)==3 else ((0,1),(1,0))
        for b in good:
            if not b&1 or (a&1 and (b.bit_count()>3 or a>b)): continue
            for c in good:
                if cost(a,8)+cost(b,8)+cost(c,8)>13: continue
                ds=[max(0,15-cost(shift(a,p,True),7)-cost(b>>1,7)-cost(c>>1,7)) for p in ps]
                for ys in product(*(opts(p,b,c) for p in ps)):
                    if sum(1 if y else min(3,d+1) for y,d in zip(ys,ds))>3: continue
                    yz=[(y,p+y-6) for p,y in zip(ps,ys) if y]
                    if len(yz)>=2:
                        sy={y for y,z in yz}; sz={z for y,z in yz}
                        if len(sy)==1:
                            if b>>(yz[0][0]-1)&1: continue
                        elif len(sz)!=1 or c>>yz[0][1]&1: continue
                    for um in flags:
                        D=[bounds((shift(a,p,um>>p&1),b>>1,c>>1),
                                  (p,y-1,p+y-7) if y else None) for p,y in zip(ps,ys)]
                        if None not in D and any(all(l<=v<=h for v,(l,h) in zip(w,D)) for w in wanted):
                            yield (a,b,c,um,*ys)

cells=list(remaining())
assert len(cells)==418,len(cells)
print("reconstructed dimension-screen cells",len(cells),flush=True)

# Set lambda[0]=mu[0]=0, nu[0]=-1 by determinant shifts. For r>4
# use minus the complement slack (trace is imposed separately).
H=sorted(horn(8),key=lambda h:(h[0].bit_count(),h))
def gaprow(h):
    return np.array([s*(m>>(i+1)).bit_count() for m,s in zip(h,(-1,-1,1))
                     for i in range(7)],dtype=np.int64)
A=[]; B=[]; ix={}; initial=[]
for j,h in enumerate(H):
    r=h[0].bit_count(); ix[h]=j
    A.append(gaprow(h) if r<=4 else -gaprow(tuple(255^m for m in h)))
    B.append((1 if r in (1,7) else 2)-(r if r<=4 else r-8))
    if r in (1,7): initial.append(j)
for s in (1,-1):
    initial.append(len(A)); A.append(s*gaprow((255,)*3)); B.append(-8*s)
AA=np.array(A); BB=np.array(B)
assert len(H)==8499
certs=[]; unresolved=[]; witness=[]; hist=Counter()

def ints(q):
    den=lcm(*(x.denominator for x in q))
    return den,[int(x*den) for x in q]

def solve(cell):
    a,b,c,um,*ys=cell
    ps=[i for i in range(7) if a>>i&1]
    yes=[]; no=[]
    for p,y in zip(ps,ys):
        for j in range(7-p,8):
            t=(p+1,j,p+j-6)
            h=tuple(255^(1<<i) for i in t)
            (yes if j==y else no).append(ix[h])
    mats=np.vstack([AA,-AA[yes]])
    rhs=np.r_[BB,-BB[yes]]
    rhs[no]+=1
    g=np.array([int(m>>i&1) for m in (a,b,c) for i in range(7)])
    g[:7]+=[int(i>0 and bool(a>>i&1) and not bool(um>>i&1)) for i in range(7)]
    free=np.flatnonzero([v>0 and not (k<7 and um>>k&1) for k,v in enumerate(g)])
    K=mats[:,free]
    R=rhs-mats@g
    use=sorted(set(initial+list(range(len(AA),len(mats)))))
    for step in range(40):
        G=K[use]; b0=R[use]
        sol=linprog([0]*len(free)+[1],A_ub=np.column_stack((-G,-np.ones(len(use)))),
                    b_ub=-b0,bounds=(0,None),method="highs")
        if not sol.success: return "solver",sol.message
        if sol.fun>1e-8:
            yy=-sol.ineqlin.marginals
            ii=np.flatnonzero(yy>1e-10)
            _,v=ints([Fraction(float(yy[i])).limit_denominator(10**6) for i in ii])
            v=[x//gcd(*v) for x in v]
            ids=[use[i] for i in ii]
            if not (all(x>0 for x in v) and
                    all(sum(x*int(K[i,j]) for i,x in zip(ids,v))<=0 for j in range(len(free))) and
                    sum(x*int(R[i]) for i,x in zip(ids,v))>0):
                return "uncertified dual",(ids,v)
            return "Farkas",list(zip(ids,v))
        den,v=ints([Fraction(float(x)).limit_denominator(10**6) for x in sol.x[:-1]])
        # Switch to Python integers if unusually large denominators occur.
        y=np.array(v,dtype=object if den*(1+max(map(abs,v),default=0))>10**14 else np.int64)
        viol=R*den-K@y
        if min(v,default=0)<0: return "uncertified primal",v
        bad=np.flatnonzero(viol>0)
        if not len(bad):
            gg=g*den; gg[free]+=np.array(v,dtype=np.int64)
            return "feasible",(den,gg.tolist())
        add=[int(i) for i in sorted(bad,key=lambda i:-viol[i])[:16] if i not in use]
        if not add: return "primal recovery",v
        use+=add
    return "iteration limit",None

for cell in cells:
    typ,data=solve(cell); hist[typ]+=1
    if typ=="Farkas": certs.append((cell,data))
    elif typ=="feasible": witness.append((cell,data))
    else: unresolved.append((cell,typ,data))
print("exact joint gap/tie feasibility, all widths",sorted(hist.items()))
print("Farkas support sizes",sorted(Counter(len(d) for c,d in certs).items()))
print("feasible examples",witness[:3],"uncertified examples",unresolved[:2])
def pack(obj):
    raw=json.dumps(obj,separators=(",",":")).encode()
    return sha256(raw).hexdigest(),base64.b85encode(zlib.compress(raw,9)).decode()
print("Farkas catalog (cell; row index and integer multiplier), SHA256 and zlib/base85:",*pack(certs))
print("all rationally feasible cells (a,b,c,unit mask,y or 0 per eligible p), SHA256 and zlib/base85:",
      *pack([c for c,d in witness]))
```
