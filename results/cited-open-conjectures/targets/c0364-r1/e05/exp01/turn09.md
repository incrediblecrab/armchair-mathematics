```python
import itertools, math, time, hashlib
from collections import Counter
from functools import lru_cache
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

start=time.monotonic()
n=8
V=[(i,j) for i in range(9) for j in range(9-i)]
ix={z:k for k,z in enumerate(V)}
I=[z for z in V if min(*z,8-sum(z))>0]
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nb(z,k):
    a,b=D[k%6]; return z[0]+a,z[1]+b
E=[]; ei={}; H=[]
for p in V:
    for k in range(3):
        q,r,t=(nb(p,j) for j in (k,k-1,k+1))
        if all(z in ix for z in (q,r,t)):
            ei[p,q]=ei[q,p]=len(E); E.append((p,q))
            row=np.zeros(45,dtype=np.int64)
            for z,c in ((p,1),(q,1),(r,-1),(t,-1)): row[ix[z]]=c
            H.append(row)
H=np.array(H); A=H[:,[ix[z] for z in I]]
B=np.zeros((42,84),dtype=np.int64)
for j,p in enumerate(I):
    for k in range(6): B[2*j:2*j+2,ei[p,nb(p,k)]]=D[k]
assert not (B@H).any()
sides=[[(i,0) for i in range(9)],[(8-i,i) for i in range(9)],
       [(0,8-i) for i in range(9)]]
gap=np.zeros((21,84),dtype=np.int64); blocked=[]
for side in sides:
    pairs=[[e for e,z in enumerate(E) if p in z] for p in side[1:-1]]
    assert all(len(z)==2 for z in pairs)
    for k,z in enumerate(pairs):
        row=7*len(blocked)+k; gap[row,z]=1
        g=np.zeros(45,dtype=np.int64)
        g[ix[side[k]]]=-1; g[ix[side[k+1]]]=2; g[ix[side[k+2]]]=-1
        assert np.array_equal(gap[row]@H,g)
    blocked.append([sum(1<<e for k,z in enumerate(pairs) if not m>>k&1 for e in z)
                    for m in range(128)])

# Use the LR rule to generate only proper Horn equalities with factorizing
# Grassmannian coefficient 1. Indices on side 3 are reversed (the -nu side).
@lru_cache(None)
def lr1(a,b,c):
    if any(x>y for x,y in zip(a,c)) or sum(a)+sum(b)!=sum(c): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    f={}; used=[0]*len(b)
    def rec(pos):
        if pos==len(cells): return 1
        i,j=cells[pos]; ans=0
        for v in range(f.get((i-1,j),-1)+1,min(i,f.get((i,j+1),i))+1):
            if used[v]==b[v] or (v and used[v]>=used[v-1]): continue
            used[v]+=1; f[i,j]=v
            ans+=rec(pos+1)
            used[v]-=1; del f[i,j]
            if ans>=2: return 2
        return ans
    return rec(0)

horn=[]
for r in range(1,8):
    subsets=list(itertools.combinations(range(1,9),r)); ixsub={v:i for i,v in enumerate(subsets)}
    shapes=[tuple(reversed([x-i-1 for i,x in enumerate(v)])) for v in subsets]
    by={}
    for i,sh in enumerate(shapes): by.setdefault(sum(sh),[]).append(i)
    ids=[]
    for i,a in enumerate(shapes):
        for j in range(i,len(subsets)):
            b=shapes[j]
            for k in by.get(sum(a)+sum(b),()):
                if lr1(a,b,shapes[k])!=1: continue
                l=ixsub[tuple(9-z for z in reversed(subsets[k]))]
                ids.append((i,j,l))
                if j!=i: ids.append((j,i,l))
    ids=np.array(sorted(ids),dtype=int)
    coeff=np.array([[8*sum(z<=k for z in s)-r*k for k in range(1,8)]
                    for s in subsets],dtype=np.int64)
    horn.append((subsets,ids,coeff))
print("factorizing Horn test counts by subset size", [len(h[1]) for h in horn],flush=True)

def generic_tightness(x):
    G=(gap@x).reshape(3,7)
    witness=None
    for r,(subs,indices,cf) in enumerate(horn,1):
        a,b,c=cf@G.T if False else (G@cf.T)
        i,j,k=indices.T; vals=a[i]+b[j]+c[k]
        assert min(vals)>=0,("boundary convention failure",r,G.tolist(),int(min(vals)))
        zeros=np.flatnonzero(vals==0)
        if witness is None and len(zeros):
            i,j,k=indices[zeros[0]]
            witness=(r,subs[i],subs[j],tuple(9-h for h in reversed(subs[k])))
    return witness

def rat(x):
    for q in (1,2,3,4,6,12,24,60,120):
        z=np.rint(q*x)
        if np.max(abs(q*x-z),initial=0)<1e-7 and np.max(abs(z),initial=0)<10**8:
            return z.astype(np.int64)
    f=[Fraction(float(a)).limit_denominator(10000) for a in x]
    q=math.lcm(*(a.denominator for a in f))
    return np.array([int(a*q) for a in f],dtype=object)
def possible(t):
    walls=blocked[0][t[0]]|blocked[1][t[1]]|blocked[2][t[2]]
    J=np.array([i for i in range(84) if not walls>>i&1],dtype=int)
    M=B[:,J]; k=len(J); x=np.zeros(84,dtype=np.int64)
    if not M.sum(axis=1).any():
        x[J]=1; return x
    res=linprog(np.r_[np.zeros(k),-np.ones(k)],A_ub=np.c_[-np.eye(k),np.eye(k)],
                b_ub=np.zeros(k),A_eq=np.c_[M,np.zeros_like(M)],b_eq=np.zeros(42),
                bounds=[(0,None)]*k+[(0,1)]*k,method='highs')
    assert res.success
    v=rat(res.x[:k]); y=rat(-res.eqlin.marginals); stress=M.T@y
    assert min(v)>=0 and not (M@v).any() and min(stress)>=0
    assert np.all((v>0)!=(stress>0))
    assert all(abs(int(a))<10**9 for a in v)
    x[J]=v; return x
def dim(T):
    p=1009; G=T.copy()%p; piv=[]
    for j in range(21):
        h=len(piv); nz=np.flatnonzero(G[h:,j])
        if not len(nz): continue
        i=h+int(nz[0]); G[[i,h]]=G[[h,i]]
        w=G[h]*pow(int(G[h,j]),-1,p)%p
        G=(G-G[:,j,None]*w)%p; G[h]=w; piv.append(j)
    free=sorted(set(range(21))-set(piv))
    Z=np.zeros((21,len(free)),dtype=np.int64)
    if not free: return 0
    Z[free,range(len(free))]=1; Z[piv,:]=-G[:len(piv),free]
    U=(Z+p//2)%p-p//2
    if not (T@U).any(): return len(free)
    from sympy.polys.matrices import DomainMatrix
    from sympy import ZZ
    return 21-DomainMatrix.from_list(T.tolist(),ZZ).rank()

rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
def canon(t):
    u=tuple(rev[x] for x in t[::-1])
    return min(t,t[1:]+t[:1],t[2:]+t[:2],u,u[1:]+u[:1],u[2:]+u[:2])
def blocks(m):
    a=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return [y-x for x,y in zip(a,a[1:])]
cs=[sum(b*(b-1)//2 for b in blocks(m)) for m in range(128)]
decr=[min((b-1 for b in blocks(m) if b>1),default=100) for m in range(128)]
# Maximal masks of the downward-closed set {cost>=18}. Opening a gap
# that splits a repeated block of length b into h,b-h lowers cost by h(b-h).
groups={}
for a in range(128):
    for b in range(a,128):
        for c in range(a,128):
            t=(a,b,c); cost=cs[a]+cs[b]+cs[c]
            if cost>=18 and cost-min(decr[a],decr[b],decr[c])<18 and t==canon(t):
                groups.setdefault(cost,[]).append(t)
print("maximal masks of cost >=18, by cost",sorted((c,len(v)) for c,v in groups.items()),flush=True)
stats=Counter(); digest=hashlib.sha256(); odd=[]; example=None; stop=False
for cv,co in sorted(groups.items()):
    for j,t in enumerate(co):
        if time.monotonic()-start>258: stop=True; break
        x=possible(t)
        # Its support is the union of all feasible supports. A linear
        # nonnegative Horn functional vanishing here vanishes on the wall:
        # x-epsilon*s remains feasible for every feasible s and small epsilon.
        eq=generic_tightness(x)
        d=dim(A[x==0])
        if eq:
            outcome="factorizes"; key=eq[0]
            if example is None and d>3: example=(t,d,eq,(gap@x).reshape(3,7).tolist())
        elif d<=1: outcome="dimension at most one"; key=d
        elif cv==18 and d==3: outcome="turn 8 full tangent exclusion"; key=d
        elif cv==19 and d==2: outcome="turns 4/5 planar exclusion"; key=d
        else:
            outcome="open"; key=d
            if len(odd)<10: odd.append((t,cv,d))
        stats[cv,outcome,key]+=1
        digest.update((repr((t,cv,d,eq))+'\n').encode())
    print("cost",cv,"classified",sum(v for (c,o,k),v in stats.items() if c==cv),
          "of",len(co),"outcomes",sorted((o,k,v) for (c,o,k),v in stats.items() if c==cv),
          "seconds",round(time.monotonic()-start,1),flush=True)
    if stop: break
print("processed",sum(stats.values()),"expected",sum(map(len,groups.values())),
      "classification sha256",digest.hexdigest(),"first generic tight wall",example,
      "uncovered examples",odd)
```
