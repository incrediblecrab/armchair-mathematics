```python
from itertools import combinations
from collections import defaultdict
from time import monotonic
import hashlib
import numpy as np
from pysat.solvers import Solver

pending = {151,152,153,154,155,156,157,158,159,161,162,163,164,165,171,173,174,179,180,181,182,183,184,185,186,187,189,190,191,192,193,198,199,201,338,339,340,341,342,343,344}

def longest(b):
    h,n,_=b.shape
    L=np.ones((h,n),np.int8); Q=L.copy()
    for d in range(1,n):
        i=np.arange(n-d); j=i+d
        l=b[:,i,j]*(1+Q[:,j]); q=b[:,i,j]*(1+L[:,i])
        L[:,i]=np.maximum(L[:,i],l); Q[:,j]=np.maximum(Q[:,j],q)
    return L.max(axis=1)

W=np.array([sum(1<<i for i in c) for c in combinations(range(16),8)
            if all(t<=2*j for j,t in enumerate(c))])
B=np.zeros((len(W),17,17),bool)
for i,j in combinations(range(1,17),2):
    B[:,i,j]=B[:,j,i]=~(((W>>(i-1))&1).astype(bool) & ~((W>>(j-1))&1).astype(bool))
branches=[]
for a in range(17):
    O=(np.arange(17)+a)%17; b=B[:,O][:,:,O]
    ix=np.flatnonzero(longest(b)<9); b=b[ix]; states=[[] for _ in ix]
    for g in range(18):
        h=int(O[(g-1)%17]); old=np.arange(17)+(np.arange(17)>=g)
        t=np.zeros((len(ix),18,18),bool); t[:,old[:,None],old]=b
        for side in (0,1):
            allowed=(O!=0)&((O<=h) if side==0 else (O>h))
            t[:,g,old]=t[:,old,g]=~allowed
            for k in np.flatnonzero(longest(t)<9): states[k].append((g,side))
    branches.extend((int(W[k]),a,s) for k,s in zip(ix,states))
branches.sort(key=lambda t:(len(t[2]),t[1],t[0]))
groups=defaultdict(list)
for ix in sorted(pending):
    w,a,st=branches[ix]; groups[a].append((ix,w,set(st)))
assert {a:len(t) for a,t in groups.items()}=={0:17,1:17,16:7}

def neg(x):
    return not x if type(x) is bool else -x

class CNF:
    def __init__(self): self.cl=[]; self.top=0
    def new(self):
        self.top+=1
        return self.top
    def add(self,*xs):
        if not any(x is True for x in xs):
            self.cl.append([x for x in xs if x is not False])
    def conj(self,x,y):
        if x is False or y is False: return False
        if x is True: return y
        if y is True or x==y: return x
        if x==-y: return False
        z=self.new()
        self.add(-z,x); self.add(-z,y); self.add(-x,-y,z)
        return z
    def either(self,x,y): return neg(self.conj(neg(x),neg(y)))
    def any(self,L):
        if True in [x is True for x in L]: return True
        L=list(dict.fromkeys(x for x in L if x is not False))
        if not L: return False
        if len(L)==1: return L[0]
        z=self.new()
        for x in L: self.add(-x,z)
        self.add(-z,*L)
        return z
    def merge(self,A,B,cap,full):
        Y=[self.new() for _ in range(min(len(A)+len(B),cap))]
        for i in range(len(A)+1):
            for j in range(len(B)+1):
                if 1<=i+j<=len(Y):
                    self.add(neg(A[i-1]) if i else False,neg(B[j-1]) if j else False,Y[i+j-1])
                if full and i+j<len(Y):
                    self.add(A[i] if i<len(A) else False,B[j] if j<len(B) else False,-Y[i+j])
        return Y
    def total(self,G,cap,full):
        G=[x for x in G if x]
        while len(G)>1:
            G=[self.merge(G[i],G[i+1],cap,full) if i+1<len(G) else G[i] for i in range(0,len(G),2)]
        return G[0] if G else []

def paths_and_holes(n,b,conj,either,anyof,opneg):
    p=list(combinations(range(n),2))
    T=[dict.fromkeys(p,True)]; Q=[dict.fromkeys(p,True)]
    for h in range(1,8):
        t={}; q={}
        for d in range(1,n):
            for i in range(n-d):
                j=i+d; u=(i+1,j) if h%2 else (i,j-1)
                t[i,j]=False if d==1 else either(t[u],conj(b[u],T[-1][u]))
        for d in range(n-1,0,-1):
            for i in range(n-d):
                j=i+d; u=(i-1,j) if h%2 else (i,j+1)
                q[i,j]=False if u not in q else either(q[u],conj(b[u],Q[-1][u]))
        T.append(t); Q.append(q)
    support={ij:[conj(Q[h][ij],T[7-h][ij]) for h in range(8)] for ij in p}
    holes=[[],[]]
    for h in range(7):
        for d,dp in enumerate((Q,T)):
            # An edge survives h outermost (respectively innermost)
            # peelings iff it is blue and has the indicated extension.
            # Next peel charges at most one edge to each eligible vertex.
            bins=defaultdict(list)
            for i,j in p:
                z=conj(b[i,j],dp[h][i,j])
                bins[i if h%2 else j].append(z)
            if d==0:
                lo=(h+1)//2; hi=n-h//2
                target=range(lo,hi-1) if h%2 else range(lo+1,hi)
            else:
                target=range(n-h-1) if h%2 else range(h+1,n)
            assert len(target)==n-h-1
            holes[d].extend(opneg(anyof(bins[x])) for x in target)
    return support,holes

# For AP9-free graphs, each peeling must count exactly all blue edges.
# Check both decompositions, including the boundary indices.
rng=np.random.default_rng(31189); samples=0
for it in range(160):
    m=9+it%7
    blue={ij:bool(rng.random()<(.18+.09*(it%6))) for ij in combinations(range(m),2)}
    sup,holes=paths_and_holes(m,blue,lambda x,y:x and y,lambda x,y:x or y,
                              any,lambda x:not x)
    if any(blue[ij] and any(s) for ij,s in sup.items()): continue
    target=7*m-28-sum(blue.values())
    assert [sum(s) for s in holes]==[target,target]
    samples+=1
print("independent inward/outward edge-accounting checks",samples,flush=True)

n=28; ps=list(combinations(range(n),2)); f=CNF()
E={ij:f.new() for ij in ps}
def e(i,j): return E[min(i,j),max(i,j)]
D={ij:f.new() for ij in ps}
def arrow(i,j): return D[i,j] if i<j else -D[j,i]
for i,j in ps:
    for k in range(n):
        if i!=k!=j:
            f.add(-e(i,k),-e(j,k),-D[i,j] if i<k<j else D[i,j])
sup,holes=paths_and_holes(n,{ij:-z for ij,z in E.items()},f.conj,f.either,f.any,neg)
never=set()
for ij,choices in sup.items():
    for z in choices: f.add(neg(z),E[ij])
    f.add(-E[ij],*choices)
    if all(z is False for z in choices): never.add(ij)
assert len(never)==28
Ar={}
for i,j in ps:
    if (i,j) in never: Ar[i,j]=Ar[j,i]=False; continue
    Ar[i,j]=f.conj(E[i,j],D[i,j]); Ar[j,i]=f.conj(E[i,j],-D[i,j])
    f.add(-E[i,j],Ar[i,j],Ar[j,i])
for v in range(n):
    for i,j in combinations((i for i in range(n) if i!=v),2):
        f.add(neg(Ar[v,i]),neg(Ar[v,j]),-e(i,j))
        f.add(neg(Ar[i,v]),neg(Ar[j,v]),-e(i,j))

# Unary outputs for exact red degree DEFICITS, not degrees. This makes
# the first-anchor lower bound on each preceding deficit a unit.
defs=[]; directional=[[],[]]
for i in range(n):
    side=[]
    for d in (0,1):
        row=[(Ar[i,j] if d==0 else Ar[j,i]) for j in range(n) if i!=j]
        U=f.total([[z] for z in row if z is not False],9,True)
        U=(U+[False]*9)[:9]; f.add(neg(U[8]))
        side.append([neg(z) for z in reversed(U[:8])])
        directional[d].append(side[-1])
    defs.append(f.merge(*side,16,True))
for G in directional:
    u=f.total(G,15,False); f.add(-u[14])

# If common neighbours are confined to an arc of size m, then
# d_i+d_j <= 26+m+2*[ij red]. Enforce its near-maximum-degree cases.
for i,j in ps:
    for guard,m in ((D[i,j],26-(j-i-1)),(-D[i,j],j-i-1)):
        for edgeval in (0,1):
            needed=6-m-2*edgeval
            if needed<=0: continue
            for t in range(needed):
                f.add(-guard,-E[i,j] if edgeval else E[i,j],
                      defs[i][t],defs[j][needed-1-t])

# In an inclusion-minimal red avoider the endpoint is already in the
# research log's normalization. Its checked exclusions give d(28)<=14
# and q<=12; these are global reductions, not assumptions about a word.
f.add(defs[27][1])
f.add(*[-e(i,27) for i in range(12)])
# A degree-16 anchor must now exist: without one the degree sum is
# at most 27*15+14=419, whereas seven peelings give at least 420.
basecl=len(f.cl); basetop=f.top

def constrain(a,v):
    O=[(a+t)%17 for t in range(17)]; vi=O.index(0); N=[b for b in O if b]
    sel=[(f.new(),w,st) for ix,w,st in groups[a]]
    f.add(*(z for z,_,_ in sel))
    for (z,*_),(y,*__) in combinations(sel,2): f.add(-z,-y)
    f.add(-defs[v][0])
    if v==27: return
    baseline=[int(i<v) for i in range(n)]; baseline[27]=2
    for i,k in enumerate(baseline):
        if k: f.add(defs[i][k-1])
    budget=28-sum(baseline)
    rem=f.total([defs[i][k:] for i,k in enumerate(baseline) if i!=v],budget+1,False)
    f.add(-rem[budget])
    # Exactly: sum(degree deficits) + 2*(number of holes) = 28.
    # Each inequality below is valid independently of the other peeling.
    for hs in holes:
        G=f.total([[z] for z in hs if z is not False],budget//2+1,False)
        if len(G)>budget//2: f.add(-G[budget//2])
        for h in range(1,min(budget//2,len(G))+1):
            f.add(-G[h-1],-rem[budget-2*h])
    for seq,offset,needed in ((list(range(v)),0,vi),(list(range(v+1,n)),vi,16-vi)):
        G=[True]+[False]*(needed+1)
        for t,i in enumerate(seq):
            r=e(v,i); out=arrow(v,i)
            for k in range(max(0,needed-(len(seq)-t)),min(t,needed)+1):
                eq=f.conj(G[k],neg(G[k+1]))
                if eq is False: continue
                total=offset+k; gap=total+int(i>v)
                for z,w,st in sel:
                    if k==needed: f.add(-z,neg(eq),-r)
                    else: f.add(-z,neg(eq),-r,out if (w>>(N[total]-1))&1 else -out)
                    if (gap,0) not in st: f.add(-z,neg(eq),r,out)
                    if (gap,1) not in st: f.add(-z,neg(eq),r,-out)
            G=[True]+[f.either(G[k],f.conj(G[k-1],r)) for k in range(1,needed+2)]
            f.add(G[max(0,needed-len(seq)+t+1)]); f.add(neg(G[needed+1]))
        f.add(G[needed])
    cy=list(range(v+1,n))+list(range(v))
    for i,j in combinations(cy,2):
        f.add(-e(v,i),-e(v,j),-e(i,j),Ar[v,i])
        f.add(-e(v,i),-e(v,j),-e(i,j),Ar[j,v])

def verify(C,proof):
    with Solver(name='m22',bootstrap_with=C) as ch:
        if not ch.propagate()[0]: return 0
        nr=0
        for line in proof:
            if line.startswith('d'): continue
            c=list(map(int,line.split())); assert c.pop()==0
            if ch.propagate(assumptions=[-z for z in c])[0]: return None
            nr+=1
            if not c or not ch.add_clause(c,no_return=False): return nr
        return nr if not ch.propagate()[0] else None

def decode(model):
    yes={z for z in model if z>0}
    R=np.zeros((n,n),dtype=np.int64)
    for ij,z in E.items(): R[ij]=z in yes
    b=np.triu(1-R,1); L=b.copy(); Q=b.copy()
    for m in range(3,10):
        ll=np.zeros_like(L); qq=np.zeros_like(Q)
        for i,j in ps:
            ll[i,j]=b[i,j]*Q[i+1:j,j].sum()
            qq[i,j]=b[i,j]*L[i,i+1:j].sum()
        L,Q=ll,qq
    rows=[format(sum(int(R[i,j])<<(j-i-1) for j in range(i+1,n)),'x') for i in range(n)]
    cnt=int((R*(R@R@R)).sum()),int(L.sum())
    print("WITNESS MC4/AP9, red edges, rows",cnt,int(R.sum())," ".join(rows),flush=True)
    assert cnt==(0,0)

cases=([(1,v) for v in range(28,20,-1)]+[(16,v) for v in (9,6,8,7)]+
       [(0,v) for v in (8,1,7,2,6,3,5,4)])
start=monotonic(); done=[]; H=hashlib.sha256()
for a,v1 in cases:
    if monotonic()-start>242: break
    del f.cl[basecl:]; f.top=basetop; constrain(a,v1-1)
    with Solver(name='g4',bootstrap_with=f.cl,with_proof=True) as s:
        s.conf_budget(46000); res=s.solve_limited()
        if res is True: decode(s.get_model()); break
        if res is None: nr="UNKNOWN"
        else:
            nr=verify(f.cl,s.get_proof())
            if nr is not None:
                done.append((a,v1,nr)); H.update(f"{a} {v1} {nr}\n".encode())
    print("cut,anchor,checked additions,elapsed",a,v1,nr,round(monotonic()-start,1),flush=True)
print("new checked",done,"digest",H.hexdigest())
print("remaining including untested",sorted(set(cases)-{(a,v) for a,v,_ in done}))
```
