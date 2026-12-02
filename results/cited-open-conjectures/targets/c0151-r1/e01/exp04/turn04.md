```python
import itertools as it
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, vstack

# Seek ONE proof for all 21 independent weights: multiply each quadratic
# Gram gap by a nonnegative weight monomial, symmetrize over S7, then ask
# whether a nonzero combination has every polynomial coefficient >= 0.
E = list(it.combinations(range(7), 2))
idx = {e:i for i,e in enumerate(E)}
B = np.array([[int(set(e).isdisjoint(f)) for f in E] for e in E], dtype=np.int64)
J = np.ones_like(B)
C = np.array([[int(v in e) for e in E] for v in range(7)], dtype=np.int64)
perm = np.array([[idx[tuple(sorted((p[a],p[b])))] for a,b in E]
                 for p in it.permutations(range(7))], dtype=np.int64)
def orbit_table(d):
    def code(t): return sum(int(a)*21**i for i,a in enumerate(t))
    powers = 21**np.arange(d)
    lut = np.full(21**d,-1,dtype=np.int32)
    reps = []
    for t in it.combinations_with_replacement(range(21),d):
        if lut[code(t)] < 0:
            lut[np.sort(perm[:,t],axis=1)@powers] = len(reps)
            reps.append(t)
    return reps,lut

bank = {}
def add(name,N,d):
    H = 4*d*d*J-9*(d*B+N)**2
    g = np.gcd.reduce(np.abs(H.ravel()))
    H //= max(1,g)
    bank.setdefault(H.tobytes(),(name,H))
add("zero",0*J,1)
for k in range(1,11):
    add("inc"+str(k),k*(7*C.T@C-4*J),70)
simp = 3*np.eye(3,dtype=np.int64)-1
I = np.eye(3,dtype=np.int64)
eq = []
for m in it.combinations(range(21),3):
    ends = set().union(*(set(E[i]) for i in m))
    if len(ends)!=6: continue
    h, = set(range(7))-ends
    group = {v:k for k,i in enumerate(m) for v in E[i]}
    if h==6:
        pass
    for q in (0,1,2,3):
        L = np.zeros((21,3),dtype=np.int64)
        for i,(a,b) in enumerate(E):
            if h in (a,b): L[i]=4*I[group[b if a==h else a]]
            elif group[a]==group[b]: L[i]=4*I[group[a]]
            else: L[i]=q*(I[group[a]]+I[group[b]])
        add("match"+str(q),L@simp@L.T,48)
    for k,i in enumerate(m):
        w = np.zeros(21,dtype=np.int64)
        w[list(m)]=3
        w[i]=1
        for v in E[i]: w[idx[tuple(sorted((h,v)))]]=1
        eq.append(w)
for a,b in it.combinations(range(21),2):
    if not B[a,b]: continue
    cls = {v:k for k,i in enumerate((a,b)) for v in E[i]}
    for q in (0,1,2):
        L=[]
        for x,y in E:
            u,v=cls.get(x,2),cls.get(y,2)
            if u==v: row=4*I[u]
            elif 2 in (u,v): row=4*I[min(u,v)]
            else: row=q*(I[u]+I[v])
            L.append(row)
        L=np.array(L)
        add("disjoint2_"+str(q),L@simp@L.T,48)
for T in it.combinations(range(7),3):
    out=sorted(set(range(7))-set(T))
    A=np.zeros((7,6),dtype=np.int64)
    A[list(T),:2]=1
    for j,v in enumerate(out): A[v,j+2]=2
    L=C.T@A
    add("triple",L@(6*np.eye(6,dtype=np.int64)-1)@L.T,48)
H=np.stack([h for _,h in bank.values()])
names=[n for n,_ in bank.values()]
eq=np.unique(eq,axis=0)
eqgap=np.stack([(H@w)@w for w in eq])
assert eqgap.max()==0
ij=np.array(list(it.product(range(21),repeat=2)))
print("Gram bank",len(H),"equality faces",len(eq),flush=True)

for d in (2,3):
    seeds,_=orbit_table(d)
    rows,lut=orbit_table(d+2)
    cols=[]; src=[]
    for t in seeds:
        ids=np.flatnonzero((eqgap[(eq[:,t]>0).all(axis=1)]==0).all(axis=0))
        if not len(ids): continue
        v=np.sort(np.column_stack((np.tile(t,(441,1)),ij)),axis=1)
        rr=lut[v@(21**np.arange(d+2))]
        assert min(rr)>=0
        sel=np.unique(rr)
        sub=np.stack([H[ids].reshape(-1,441)[:,rr==r].sum(axis=1) for r in sel],axis=1)
        # Within a single seed all Grams producing the same symmetrized
        # coefficient vector are interchangeable.
        _,unique=np.unique(sub,axis=0,return_index=True)
        for j in unique:
            col=np.zeros(len(rows),dtype=np.int64)
            col[sel]=sub[j]
            cols.append(col)
            src.append((t,ids[j]))
    A=np.array(cols,dtype=np.int64).T
    # Eliminate a column if it has a negative entry in a row where no
    # surviving column can contribute anything positive.
    ids=np.arange(A.shape[1])
    while len(ids):
        a=A[:,ids]
        keep=~(a[a.max(axis=1)<=0]<0).any(axis=0)
        if keep.all(): break
        ids=ids[keep]
    print("degree",d,"rows",len(rows),"columns",len(cols),"survive",len(ids),flush=True)
    if not len(ids): continue
    a=A[:,ids]
    a=a/np.maximum(np.abs(a).max(axis=1,keepdims=True),1)
    res=linprog(np.zeros(len(ids)),A_ub=-csc_matrix(a),b_ub=np.zeros(len(rows)),
                A_eq=csc_matrix(np.ones((1,len(ids)))),b_eq=[1.],method="highs")
    print("LP",res.message,flush=True)
    if res.success:
        from fractions import Fraction
        from math import lcm,gcd
        from functools import reduce
        active=np.flatnonzero(res.x>1e-10)
        fs=[Fraction(float(res.x[j]/max(res.x))).limit_denominator(10**7) for j in active]
        den=lcm(*(f.denominator for f in fs))
        z=np.array([int(f*den) for f in fs],dtype=object)
        z//=reduce(gcd,z)
        exact=A[:,ids[active]].astype(object)@z
        print("active",len(active),"exact min",min(exact),"negative rows",sum(exact<0))
        for j,k in zip(active,z):
            t,h=src[ids[j]]
            print("term",t,names[h],"bank index",h,"integer coefficient",k)
        if min(exact)>=0:
            print("GLOBAL EXACT CERTIFICATE",flush=True)
            break
```
