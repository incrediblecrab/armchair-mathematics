```python
from collections import Counter
import numpy as np

N = 3265920
p = 3**np.arange(6,dtype=np.int64)
b = 729**np.arange(6,dtype=np.int64)
V = (np.arange(729)[:,None]//p%3).astype(np.int16)
neg = ((-V%3)@p).astype(np.int16)
add = (((V[:,None]+V)%3)@p).astype(np.int16)
I = np.eye(6,dtype=np.int16)
J = I+np.ones_like(I)
Ji = (2*I-J)%3
assert np.array_equal(J@Ji%3,I)
B = np.column_stack((I,-np.ones(6,dtype=np.int16)))%3
def refl(Y,r):
    return (Y+((Y@r)*int(r@r)%3)[:,None]*r)%3
w,v = (np.array(r,dtype=np.int16) for r in ([1,2,0,0,0,0,0],[1,1,1,1,2,0,0]))
G = [B[:,[1,2,3,4,5,6]],B[:,[1,2,0,3,4,5]],refl(refl(B,w),v)[:,:6]]
def pack(R):
    return np.where((R[...,0]>neg[R[...,0]])[...,None],neg[R],R)@b
def unpack(K):
    return (np.asarray(K)[...,None]//b%729).astype(np.int16)
def mat(K):
    return V[unpack(K)]
def key(M):
    return pack((M%3)@p)
def inv(M):
    return (J@M.T@Ji)%3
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
for g in G:
    assert np.array_equal(inv(g)@g%3,I)
ops,rt = [conj(g) for g in G],[right(g) for g in G]
reps = [50054432356593028,2467351071268362,16630614584489070,33384770672472837,
        22102791104213734,98709214496552184,10125211798124413,32018312096308481,
        105307919560018391,76628063097758057,84250498627310325,108400530370453084,
        145015637888969404,56686793024801152,78692213312918407,63350767412318317,
        4066679737675779,56654808420506194,76027104760828786,116202226162977189]
orders = np.array([1,5,8,4,2,7,7,6,3,9,9,3,3,9,9,12,6,4,6,3])
centralpiv = [4,11,8,19,12]
trans = {}
cs = []
for ci,k in enumerate(reps):
    seen = front = np.array([k],dtype=np.int64)
    withtrans = ci in centralpiv
    if withtrans:
        tr = tf = np.array([int(key(I))],dtype=np.int64)
    while len(front):
        R = unpack(front)
        u,idx = np.unique(np.concatenate([op(R) for op in ops]),return_index=True)
        loc = np.searchsorted(seen,u)
        fresh = seen[np.minimum(loc,len(seen)-1)]!=u
        front = u[fresh]
        if withtrans:
            Q = unpack(tf)
            tf = np.concatenate([pack(t[Q]) for t in rt])[idx[fresh]]
            z = np.r_[seen,front]
            si = np.argsort(z)
            seen,tr = z[si],np.r_[tr,tf][si]
        else:
            seen = np.union1d(seen,front)
    if withtrans:
        trans[ci] = (seen,tr)
    cs.append(seen)
sizes = np.array([len(c) for c in cs])
u = np.concatenate(cs)
si = np.argsort(u)
keys,labels = u[si],np.repeat(np.arange(len(cs),dtype=np.uint8),sizes)[si]
assert len(keys)==N and np.all(keys[:-1]<keys[1:])
del si,u
print("Class partition verified; computing normalizers of all elementary abelian subgroups.",flush=True)
def loc(A,K):
    j = np.searchsorted(A,K)
    assert np.array_equal(A[j],K)
    return j
for pi,ci in enumerate(centralpiv):
    x = reps[ci]
    r = int(orders[ci])
    op = conj(mat(x))
    C = np.concatenate([z[op(unpack(z))==z] for z in np.array_split(keys,64)])
    n = len(C)
    assert n*len(cs[ci])==N
    Crows = unpack(C)
    lab = labels[loc(keys,C)]
    xi,ident = (int(loc(C,k)) for k in (x,reps[0]))
    tab = np.empty((n,n),dtype=np.int16)
    for j,M in enumerate(V[Crows]):
        tab[:,j] = loc(C,pack(right(M)[Crows]))
    ix = np.arange(n)
    iv = np.argmax(tab==ident,axis=0)
    assert np.all(tab[iv,ix]==ident)
    def images(a):
        return tab[tab[iv[:,None],np.atleast_1d(a)],ix[:,None]]
    def ets(E):
        return tuple(sorted(map(int,E)))
    E0 = ets([ident,xi]+([tab[xi,xi]] if r==3 else []))
    allE,local = [],{}
    def record(E,gens):
        if E in local:
            return
        i = len(allE)
        allE.append((E,gens))
        for im in np.unique(np.sort(images(E),axis=1),axis=0):
            local[tuple(map(int,im))]=i
    record(E0,[xi])
    for E,gens in allE:
        if np.any(np.isin(lab[list(E)],centralpiv[:pi])):
            continue
        ok = orders[lab]==r
        for g in gens:
            ok &= (tab[:,g]==tab[g,:])
        ok[list(E)] = False
        for y in np.flatnonzero(ok):
            if not ok[y]:
                continue
            A = list(E)
            Ey = tab[A,y]
            Enew = ets(np.r_[A,Ey,tab[Ey,y]] if r==3 else np.r_[A,Ey])
            assert len(Enew)==r*len(E)
            ok[list(Enew)]=False
            record(Enew,gens+[int(y)])
    processed=set()
    stats=Counter()
    for ei,(E,gens) in enumerate(allE):
        if ei in processed or np.any(np.isin(lab[list(E)],centralpiv[:pi])):
            continue
        targets=[j for j in E if lab[j]==ci]
        ckeys,transporters=trans[ci]
        hs=[]
        imgs=images(gens)
        for y in targets:
            g=mat(transporters[loc(ckeys,C[y])])
            assert key(inv(g)@mat(x)@g)==C[y]
            e2=ets(loc(C,conj(inv(g))(Crows[list(E)])))
            processed.add(local[e2])
            mask=np.zeros(n,dtype=bool)
            mask[list(e2)]=True
            good=np.all(mask[imgs],axis=1)
            if np.any(good):
                hs.append(pack(right(g)[Crows[good]]))
        H=np.sort(np.concatenate(hs))
        h=len(H)
        assert np.all(H[:-1]<H[1:]) and N%h==0 and ei in processed
        hit=set(map(int,labels[loc(keys,H)]))
        missed=sorted(set(range(len(cs)))-hit)
        D=int(sizes[missed].sum())
        stats[len(E),h]+=1
        print("p-local","anchor",ci,"E generators",C[gens].tolist(),"|E|",len(E),"|N|",h,
              "degree",N//h,"D",D,"missed",missed,flush=True)
    print("anchor",ci,"counts (|E|,|N|):",dict(stats),flush=True)
print("For p=5,7 elementary abelian E is Sylow of prime order. Normalizers 5:4 and 7:3 lie in coordinate A7.",flush=True)
```
