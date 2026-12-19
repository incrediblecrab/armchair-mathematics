```python
from collections import Counter
import itertools
from fractions import Fraction
import numpy as np
import networkx as nx

N = 3265920
p = 3**np.arange(6,dtype=np.int64)
b = 729**np.arange(6,dtype=np.int64)
V = (np.arange(729)[:,None]//p%3).astype(np.int16)
neg = ((-V%3)@p).astype(np.int16)
add = (((V[:,None]+V)%3)@p).astype(np.int16)
I = np.eye(6,dtype=np.int16)
J = I+np.ones_like(I)
Ji = (2*I-J)%3
B = np.column_stack((I,-np.ones(6,dtype=np.int16)))%3
def pack(R):
    return np.where((R[...,0]>neg[R[...,0]])[...,None],neg[R],R)@b
def unpack(K):
    return (np.asarray(K)[...,None]//b%729).astype(np.int16)
def mat(K):
    return V[unpack(K)]
def key(M):
    return pack((M%3)@p)
def inv(M):
    return (J@np.swapaxes(M,-1,-2)@Ji)%3
def right(M):
    return ((V@M%3)@p).astype(np.int16)
def conj(g):
    rt = right(g)
    terms = [list(zip(np.flatnonzero(r),r[r!=0])) for r in inv(g)]
    def step(R):
        A = rt[R]
        Z = neg[A]
        out = np.empty_like(A)
        for i,ls in enumerate(terms):
            j,t = ls[0]
            x = (A if t==1 else Z)[:,j]
            for j,t in ls[1:]:
                x = add[x,(A if t==1 else Z)[:,j]]
            out[:,i] = x
        return pack(out)
    return step
def refl(Y,r):
    return (Y+((Y@r)*int(r@r)%3)[:,None]*r)%3
w,v = (np.array(r,dtype=np.int16) for r in ([1,2,0,0,0,0,0],[1,1,1,1,2,0,0]))
G = [B[:,[1,2,3,4,5,6]],B[:,[1,2,0,3,4,5]],refl(refl(B,w),v)[:,:6]]
idkey = int(key(I))
def closure(gs):
    rt = [right(mat(g)) for g in gs]
    seen = front = np.array([idkey],dtype=np.int64)
    while len(front):
        R = unpack(front)
        u = np.unique(np.concatenate([pack(t[R]) for t in rt]))
        front = np.setdiff1d(u,seen,assume_unique=True)
        seen = np.union1d(seen,front)
    return seen

reps = [50054432356593028,2467351071268362,16630614584489070,33384770672472837,
        22102791104213734,98709214496552184,10125211798124413,32018312096308481,
        105307919560018391,76628063097758057,84250498627310325,108400530370453084,
        145015637888969404,56686793024801152,78692213312918407,63350767412318317,
        4066679737675779,56654808420506194,76027104760828786,116202226162977189]
orders = np.array([1,5,8,4,2,7,7,6,3,9,9,3,3,9,9,12,6,4,6,3])
ops,rt = [conj(g) for g in G],[right(g) for g in G]
cs = []
for ci,k in enumerate(reps):
    seen = front = np.array([k],dtype=np.int64)
    tf = tr = np.array([idkey],dtype=np.int64)
    while len(front):
        R = unpack(front)
        u,idx = np.unique(np.concatenate([op(R) for op in ops]),return_index=True)
        loc = np.searchsorted(seen,u)
        fresh = seen[np.minimum(loc,len(seen)-1)]!=u
        front = u[fresh]
        if ci==4:
            Q = unpack(tf)
            tf = np.concatenate([pack(t[Q]) for t in rt])[idx[fresh]]
            z = np.r_[seen,front]
            si = np.argsort(z)
            seen,tr = z[si],np.r_[tr,tf][si]
        else:
            seen = np.union1d(seen,front)
    cs.append(seen)
    if ci==4:
        transport = tr
sizes = np.array([len(c) for c in cs])
u = np.concatenate(cs)
si = np.argsort(u)
keys,labels = u[si],np.repeat(np.arange(len(cs),dtype=np.uint8),sizes)[si]
assert len(keys)==N and np.all(keys[:-1]<keys[1:])
def loc(A,K):
    j = np.searchsorted(A,K)
    assert np.array_equal(A[j],K)
    return j
def report(tag,H):
    counts = np.bincount(labels[loc(keys,H)],minlength=len(cs))
    fix,m = np.divmod((N//len(H))*counts,sizes)
    assert np.all(m==0) and fix@sizes==N
    missed = np.flatnonzero(fix==0)
    D = int(sizes[missed].sum())
    print(tag,"order",len(H),"degree",N//len(H),"D",D,"delta",Fraction(D,N),
          "missed",missed.tolist(),"order histogram",
          {int(d):int(counts[orders==d].sum()) for d in np.unique(orders) if counts[orders==d].sum()},
          flush=True)

a = 50039174184864228
A = mat(a)
P = set()
g = I.copy()
for _ in range(5):
    P.add(int(key(g)))
    g = g@A%3
normal = []
for pi in itertools.permutations(range(7)):
    if sum(pi[i]>pi[j] for i in range(7) for j in range(i+1,7))%2==0:
        g = B[:,pi[:6]]
        if int(key(inv(g)@A%3@g)) in P:
            normal.append(int(key(g)))
assert len(normal)==20
for t in (13994581909828467,14728524584598702):
    S = closure([a,t])
    assert len(S)==360
    H = closure([a,t]+normal)
    assert len(H)==720
    report("degree-4536 seed "+str(t),H)

x = reps[4]
T = cs[4]
op = conj(mat(x))
C = np.concatenate([z[op(unpack(z))==z] for z in np.array_split(keys,64)])
assert len(C)==1152
es = [
    [x],
    [x,728039425627759],
    [x,1281375416618932],
    [x,3213068465215948],
    [x,728039425627759,1281375416618932],
    [x,728039425627759,4408940092596393],
    [x,728039425627759,1281375416618932,26642150599594774],
    [x,728039425627759,4408940092596393,5662523925280807],
]
V7 = np.column_stack((V,-V.sum(axis=1)%3))
norms = (V7*V7).sum(axis=1)%3
geoms = []
for q in range(3):
    ix = np.flatnonzero((np.arange(729)<neg)&(norms==q))
    table = np.full(729,-1,dtype=np.int16)
    table[ix] = table[neg[ix]] = np.arange(len(ix))
    adj = V7[ix]@V7[ix].T%3==0
    np.fill_diagonal(adj,False)
    cl = np.array([sorted(c) for c in nx.find_cliques(nx.from_numpy_array(adj))
                   if len(c)==(4 if q==0 else 6)])
    assert len(cl)==(280 if q==0 else 567)
    geoms.append((ix,table,cl))
for egs in es:
    E = closure(egs)
    hs = []
    for y in E[E!=idkey]:
        g = mat(transport[loc(T,y)])
        cand = pack(right(g)[unpack(C)])
        M = mat(cand)
        ok = np.ones(len(M),dtype=bool)
        for z in egs:
            ok &= np.isin(key(inv(M)@mat(z)%3@M),E)
        hs.append(cand[ok])
    H = np.sort(np.concatenate(hs))
    assert np.all(H[1:]>H[:-1])
    S = np.array([idkey],dtype=np.int64)
    gs = []
    while len(S)<len(H):
        gs.append(int(np.setdiff1d(H,S,assume_unique=True)[0]))
        S = closure(gs)
    assert np.array_equal(H,S)
    fixed = {}
    keep = np.ones(len(T),dtype=bool)
    for k in gs:
        keep &= conj(mat(k))(unpack(T))==T
    fixed["involutions"] = int(keep.sum())
    for q,(ix,table,cl) in enumerate(geoms):
        pts = np.ones(len(ix),dtype=bool)
        obj = np.ones(len(cl),dtype=bool)
        for k in gs:
            perm = table[right(mat(k))[ix]]
            pts &= perm==np.arange(len(ix))
            obj &= np.all(np.sort(perm[cl],axis=1)==cl,axis=1)
        fixed["norm "+str(q)] = int(pts.sum())
        fixed["planes" if q==0 else "frames "+str(q)] = int(obj.sum())
    report("N(E), |E|="+str(len(E)),H)
    print("  E generators",egs,"normalizer generators",gs,"common fixed objects",fixed,flush=True)
```
