```python
from collections import Counter, deque
from itertools import combinations
import numpy as np
import sympy as s
from sympy.combinatorics import Permutation, PermutationGroup

# Target the sporadic triple cover on 990 vertices. Construct it from
# the 330-vertex quotient, not from a proposed intersection array.
mg = [Permutation(list(bytes.fromhex(t)), size=24) for t in (
    '0102030405060708090a0b0c0d0e0f101112131415160017',
    '17160b0f1109130d14051002150712030a040e06080c0100',
    '0010030802130d0e0904050a010c1115060f12140b071617')]
M = PermutationGroup(mg)
M22 = M.stabilizer(23).stabilizer(22)
sw = next(p for p in (mg[0]*mg[1]*~mg[0], ~mg[0]*mg[1]*mg[0])
          if p(22)==23 and p(23)==22)
M22a = PermutationGroup(M22.generators+[sw])
assert (M22.order(),M22a.order())==(443520,887040)
P = sum(1<<j for j in (0,1,5,6,7,9,11))
C = [0]
for j in range(12):
    C += [w^(P<<j) for w in C]
C = [w|((w.bit_count()%2)<<23) for w in C]
O = sorted(w for w in C if w.bit_count()==8 and w>>22==0)
n = len(O)
assert n==330
ind = {w:i for i,w in enumerate(O)}
points = [[j for j in range(22) if w>>j&1] for w in O]
edges = [(i,j) for i,j in combinations(range(n),2) if not O[i]&O[j]]
nb = [[] for _ in O]
for i,j in edges:
    nb[i].append(j); nb[j].append(i)
assert all(len(row)==7 for row in nb)
def ball(root,radius):
    d = {root:0}; par = {}; q = [root]
    for v in q:
        if d[v]==radius: continue
        for w in nb[v]:
            if w not in d:
                par[w]=v; d[w]=d[v]+1; q.append(w)
    return d,par,q
d,par,q = ball(0,n)
assert Counter(d.values())=={0:1,1:7,2:42,3:168,4:112}
tree = {tuple(sorted(e)) for e in par.items()}
bit = {}
m = 0
for v,w in edges:
    b = 0 if (v,w) in tree else 1<<m
    if b: m+=1
    bit[v,w]=(b,0); bit[w,v]=(0,b)
assert m==826

# F3 voltage cochains, normalized to zero on the spanning tree.
# Each row is represented by disjoint bitsets of +1 and -1 entries.
def add(x,y):
    p,n=x; q,m=y
    Z=~(p|n); W=~(q|m)
    return ((p&W)|(q&Z)|(n&m),(n&W)|(m&Z)|(p&q))
def neg(x): return x[1],x[0]
piv = {}
def insert(row):
    p,n=row
    while p|n:
        v=p|n; b=v&-v
        old=piv.get(b)
        if old is None:
            piv[b]=(p,n) if p&b else (n,p)
            return
        p,n=add((p,n),neg(old) if p&b else old)

# Every fundamental cycle of a radius-three ball must have zero
# voltage: its length is at most seven but antipodes are eight apart.
for r in range(n):
    ds,ps,qs=ball(r,3)
    path={r:(0,0)}
    for w in qs[1:]:
        v=ps[w]; path[w]=add(path[v],bit[v,w])
    for v in qs:
        for w in nb[v]:
            if w>v and w in ds and ps.get(w)!=v and ps.get(v)!=w:
                insert(add(add(path[v],bit[v,w]),neg(path[w])))
print("Short-cycle voltage quotient: variables",m,"rank",len(piv),
      "nullity",m-len(piv),flush=True)

def baseperm(p):
    return [ind[sum(1<<p(j) for j in cc)] for cc in points]
def reduced(G):
    out=[]; H=PermutationGroup([Permutation(list(range(24)))])
    for g in G.generators:
        if not H.contains(g):
            out.append(g); H=PermutationGroup(out)
    assert H.order()==G.order()
    return out

# A central 3-cover lifting M22 has an M22-fixed voltage class.
if m-len(piv)>1:
    for gen in reduced(M22):
        g=baseperm(gen); tr={0:(0,0)}
        for w in q[1:]:
            v=par[w]; tr[w]=add(tr[v],bit[g[v],g[w]])
        for v,w in edges:
            if (v,w) not in tree:
                insert(add(add(add(tr[v],bit[g[v],g[w]]),neg(tr[w])),neg(bit[v,w])))
    print("M22-fixed nullity",m-len(piv),flush=True)
assert m-len(piv)==1
ap=an=0
for j in reversed(range(m)):
    b=1<<j
    if b not in piv:
        ap|=b; continue
    a,c=piv[b]
    val=((a&an).bit_count()+(c&ap).bit_count()-(a&ap).bit_count()-(c&an).bit_count())%3
    if val==1: ap|=b
    if val==2: an|=b
def value(row):
    a,c=row
    return ((a&ap).bit_count()+(c&an).bit_count()-(a&an).bit_count()-(c&ap).bit_count())%3
assert ap|an and not any(value(row) for row in piv.values())
wgt={e:value(b) for e,b in bit.items()}
def lift(p):
    g=baseperm(p)
    for sign in (1,-1):
        f=[0]*n
        for w in q[1:]:
            v=par[w]; f[w]=(f[v]+wgt[g[v],g[w]]-sign*wgt[v,w])%3
        if all((f[w]-f[v]-wgt[g[v],g[w]]+sign*wgt[v,w])%3==0 for v,w in edges):
            return np.array([3*g[v]+(sign*t+f[v])%3 for v in range(n) for t in range(3)],np.int32)
    raise ValueError("base permutation does not lift")

def certify(B,C):
    d=len(B); k=B[0]; b=B+[0]; c=[0]+C; x=s.Symbol("x")
    a=[k-c[i]-b[i] for i in range(d+1)]
    def Q(v): return s.Poly(v,x,domain=s.QQ)
    f,g=Q(1),Q(x-a[0])
    for j in range(1,d+1): f,g=g,Q(x-a[j])*g-b[j-1]*c[j]*f
    R=sorted((l,r,h) for h,e in g.factor_list()[1] for (l,r),z in
             h.intervals(eps=s.Rational(1,10**9)))
    assert len(R)==d+1 and R[-1][:2]==(k,k) and all(R[j][1]<R[j+1][0] for j in range(d))
    l,r,h=R[-2]; u=[Q(1),Q(x/k).rem(h)]
    for j in range(1,d):
        u.append(((Q(x-a[j])*u[j]-c[j]*u[j-1]).mul_ground(s.Rational(1,b[j]))).rem(h))
    def D(i,j):return (i*i*(1-u[j])-j*j*(1-u[i])).rem(h)
    def sign(q):
        if q.is_zero:return 0
        L,R=l,r
        while True:
            lo=hi=0
            for v in q.all_coeffs():
                pr=(lo*L,lo*R,hi*L,hi*R)
                lo,hi=min(pr)+v,max(pr)+v
            if lo>0:return 1
            if hi<0:return -1
            L,R=h.refine_root(L,R,eps=(R-L)/4)
    return (str(s.factor(g.as_expr())),str(h.as_expr()),str((l,r)),
            [str(v.as_expr()) for v in u],
            [(i,str(D(i,d-1).as_expr()),sign(D(i,d-1)),
              str(D(i,d).as_expr()),sign(D(i,d))) for i in range(d//2+1,d-1)])

deck=np.array([3*v+(t+1)%3 for v in range(n) for t in range(3)],np.int32)
cover_neigh={3*w+wgt[0,w] for w in nb[0]}
for name,G in (("lifts of M22",M22),("lifts of M22:2",M22a)):
    gs=[lift(p) for p in reduced(G)]+[deck]
    # The kernel on base vertices consists precisely of the translations:
    # sign -1 over the identity would negate a nonzero cohomology class.
    H=G.subgroup_search(lambda p: all(O[0]>>p(i)&1 for i in points[0]))
    assert H.order()*n==G.order()
    hs=[lift(p) for p in reduced(H)]
    assert all(p[0]==0 for p in hs)
    N=3*n; ix=np.arange(N,dtype=np.int32)
    par1=np.full(N,-1,np.int32); by=np.full(N,-1,np.int16); par1[0]=0; qq=[0]
    for v in qq:
        for j,g in enumerate(gs):
            y=int(g[v])
            if par1[y]<0: par1[y]=v; by[y]=j; qq.append(y)
    assert len(qq)==N
    lab=np.full(N,-1,np.int32); reps=[]; sizes=[]
    for v in range(N):
        if lab[v]>=0: continue
        i=len(reps); reps.append(v); lab[v]=i; qq=[v]
        for w in qq:
            for g in hs:
                t=int(g[w])
                if lab[t]<0: lab[t]=i; qq.append(t)
        sizes.append(len(qq))
    r=len(reps); T=np.zeros((r,r,r),np.int64); star=[]
    gi=[np.argsort(g) for g in gs]
    for j,y in enumerate(reps):
        z=y; back=ix
        while z:
            back=gi[by[z]][back]; z=par1[z]
        assert back[y]==0
        a=lab[back]; star.append(int(a[0]))
        T[:,j,:]=np.bincount(a*r+lab,minlength=r*r).reshape(r,r)
    assert all(star[star[i]]==i for i in range(r)) and np.array_equal(T[0],np.eye(r))
    assert np.all(T.sum(axis=2)==np.array(sizes)[:,None])
    comm=all(np.array_equal(T[i]@T[j],T[j]@T[i]) for i,j in combinations(range(r),2))
    print(name,"degree",N,"|H|",H.order(),"rank",r,"subdegrees",sizes,"commutative",comm,flush=True)
    if not comm: continue
    blocks=[tuple(sorted({i,star[i]})) for i in range(1,r) if i<=star[i]]
    moves=[T[list(bb)].sum(axis=0) for bb in blocks]
    counts=Counter(); found=[]; rejects=[]
    def visit(A,start,chosen):
        dist=np.full(r,-1,np.int32); dist[0]=0; qq=[0]
        for j in qq:
            for v in np.flatnonzero(A[j]):
                if dist[v]<0:dist[v]=dist[j]+1; qq.append(int(v))
        d=int(max(dist))
        if len(qq)==r and d<=4:
            counts["d<=4"]+=1<<(len(blocks)-start); return
        if len(qq)<r:
            counts["disconnected"]+=1
        else:
            counts["d="+str(d)]+=1
            B=[]; C=[]
            for j in range(d+1):
                lay=np.flatnonzero(dist==j)
                vals=A[lay]@(dist[:,None]==np.array([j-1,j,j+1]))
                if np.any(vals!=vals[0]):
                    rejects.append((chosen,j,np.unique(vals,axis=0).tolist()))
                    break
                if j:C.append(int(vals[0,0]))
                if j<d:B.append(int(vals[0,2]))
            else:
                neigh=np.flatnonzero(np.isin(lab,[i for h in chosen for i in blocks[h]]))
                found.append((chosen,"original voltage graph" if set(neigh)==cover_neigh else "other",
                              B,C,certify(B,C)))
        for j in range(start,len(blocks)): visit(A+moves[j],j+1,chosen+(j,))
    visit(np.zeros((r,r),np.int64),0,())
    assert sum(counts.values())==1<<len(blocks)
    print("EXHAUSTED; transpose blocks",blocks,"counts including empty",dict(counts),
          "DR certificates",found,"other long-diameter unions",rejects,flush=True)
```
