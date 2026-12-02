```python
from collections import Counter
from itertools import combinations
import numpy as np
import sympy as sp
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

# Exhaust every transitive M11 action up to permutation equivalence, rather
# than choosing stabilizers from a catalogue or from particular Golay objects.
def cycles(*cc):
    p = list(range(11))
    for c in cc:
        for i,j in zip(c,c[1:]+c[:1]):
            p[i-1] = j-1
    return bytes(p)

gens = [cycles(tuple(range(1,12))), cycles((3,7,11,8),(4,10,5,6))]
one = bytes(range(11))
elements = [one]
index = {one:0}
tables = [bytes.maketrans(one,g) for g in gens]
for p in elements:
    for t in tables:
        q = p.translate(t)
        if q not in index:
            index[q] = len(elements)
            elements.append(q)
n = len(elements)
assert n == 7920
P = np.array([list(p) for p in elements],dtype=np.uint16)
def key(a,b,c,d):
    return (a<<12)|(b<<8)|(c<<4)|d
k4 = key(*P[:,:4].T)
assert len(np.unique(k4)) == n
look = np.full(65536,65535,np.uint16)
look[k4] = np.arange(n)
mul = np.empty((n,n),np.uint16)
a,b,c,d = P[:,:4].T
for i,p in enumerate(P):
    mul[i] = look[key(p[a],p[b],p[c],p[d])]
assert mul.max() == n-1
ids = np.arange(n,dtype=np.uint16)
iv = look[key(*np.argsort(P,axis=1)[:,:4].astype(np.uint16).T)]
assert np.all(mul[ids,iv]==0) and np.all(mul[iv,ids]==0)
gg = tuple(index[g] for g in gens)
assert np.array_equal(mul[0],ids)

def closure(gs):
    seen = np.zeros(n,bool)
    seen[0] = True
    fr = np.array([0],np.uint16)
    while len(fr):
        new = []
        for g in gs:
            z = mul[g,fr]
            z = z[~seen[z]]
            seen[z] = True
            if len(z):
                new.append(z)
        if not new:
            break
        fr = np.concatenate(new)
    return np.flatnonzero(seen).astype(np.uint16)

def orbit_labels(ps,m):
    if not ps:
        return np.arange(m,dtype=np.int32)
    cols = np.concatenate(ps)
    rows = np.tile(np.arange(m,dtype=np.int32),len(ps))
    adj = coo_matrix((np.ones(len(rows),np.int16),(rows,cols)),shape=(m,m)).tocsr()
    return connected_components(adj,directed=False,return_labels=True)[1]

def conj(g):
    return mul[mul[g],iv[g]]
gc = [conj(g) for g in gg]
kG = len(np.unique(orbit_labels(gc,n)))
assert kG == 10
print("M11 order",n,"conjugacy classes",kG,flush=True)

# Store all conjugates of each new subgroup. Every proper one-generator
# extension <H,g> is tried, up to left/right H multiplication on g and
# conjugation by N_G(H); these preserve the overgroup or its conjugacy class.
owner = {}
classes = []
def register(H,hg):
    hk = H.tobytes()
    if hk in owner:
        return
    j = len(classes)
    classes.append((H,hg))
    owner[hk] = j
    todo = [H]
    for A in todo:
        for p in gc:
            B = np.sort(p[A])
            z = B.tobytes()
            if z not in owner:
                owner[z] = j
                todo.append(B)
            else:
                assert owner[z]==j

register(np.array([0],np.uint16),())
for j,(H,hg) in enumerate(classes):
    if len(H)==n:
        continue
    inH = np.zeros(n,bool)
    inH[H] = True
    ok = np.ones(n,bool)
    for h in hg:
        ok &= inH[mul[mul[:,h],iv]]
    normal = np.flatnonzero(ok)
    assert np.count_nonzero(np.fromiter(owner.values(),dtype=np.int32)==j)*len(normal)==n
    ng = list(hg)
    inN = inH.copy()
    for g in normal:
        if not inN[g]:
            ng.append(int(g))
            inN[closure(ng)] = True
    assert np.array_equal(inN,ok)
    equiv = ([mul[h] for h in hg]+[mul[:,h] for h in hg]+
             [conj(g) for g in ng[len(hg):]])
    # Conjugation by H already follows from the left/right multiplications.
    lab = orbit_labels(equiv,n)
    for g in np.unique(lab,return_index=True)[1]:
        if not inH[g]:
            hnew = hg+(int(g),)
            register(closure(hnew),hnew)

assert any(len(H)==n for H,hg in classes)
print("Complete subgroup enumeration:",len(classes),"conjugacy classes;",
      len(owner),"individual subgroups; histogram by subgroup order",
      dict(sorted(Counter(len(H) for H,hg in classes).items())),flush=True)
del owner

def cert(B,C):
    d=len(B); k=B[0]; b=B+[0]; c=[0]+C; x=sp.Symbol("x")
    a=[k-b[j]-c[j] for j in range(d+1)]
    def Q(v): return sp.Poly(v,x,domain=sp.QQ)
    f,g=Q(1),Q(x-a[0])
    for j in range(1,d+1):
        f,g=g,Q(x-a[j])*g-b[j-1]*c[j]*f
    R=sorted((l,r,h) for h,e in g.factor_list()[1] for (l,r),m in
             h.intervals(eps=sp.Rational(1,10**9)))
    assert len(R)==d+1 and R[-1][:2]==(k,k) and all(R[j][1]<R[j+1][0] for j in range(d))
    l,r,h=R[-2]; u=[Q(1),Q(x/k)]
    for j in range(1,d):
        u.append(((Q(x-a[j])*u[j]-c[j]*u[j-1]).mul_ground(sp.Rational(1,b[j]))).rem(h))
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
    return (str(h.as_expr()),str((l,r)),[(i,str(D(i,d-1).as_expr()),sign(D(i,d-1)),
            str(D(i,d).as_expr()),sign(D(i,d))) for i in range(d//2+1,d-1)])

classification = Counter()
for H,hg in classes:
    m = n//len(H)
    # A multiplicity-free degree is at most sum chi(1) <= sqrt(k(G)|G|).
    if m*m > kG*n:
        classification["degree bound"]+=1
        continue
    cos = np.full(n,-1,np.int32)
    rep = []
    for g in range(n):
        if cos[g]<0:
            cos[mul[g,H]] = len(rep)
            rep.append(g)
    rep = np.array(rep,np.uint16)
    assert len(rep)==m and rep[0]==0
    lab = orbit_labels([cos[mul[h,rep]] for h in hg],m)
    _,idx = np.unique(lab,return_index=True)
    idx = np.sort(idx)
    lab = np.argsort(lab[idx])[lab]
    assert idx[0]==0 and lab[0]==0 and np.array_equal(lab[idx],np.arange(len(idx)))
    r=len(idx)
    if r<6 or r>kG:
        classification["rank<6" if r<6 else "rank>k(G)"]+=1
        continue
    T=np.zeros((r,r,r),np.int64); star=[]
    for j,y in enumerate(idx):
        v=lab[cos[mul[iv[rep[y]],rep]]]
        star.append(int(v[0]))
        T[:,j,:]=np.bincount(v*r+lab,minlength=r*r).reshape(r,r)
    assert all(star[star[i]]==i for i in range(r)) and np.array_equal(T[0],np.eye(r))
    assert np.all(T.sum(axis=2)==np.bincount(lab)[:,None])
    if not all(np.array_equal(T[i]@T[j],T[j]@T[i]) for i,j in combinations(range(r),2)):
        classification["noncommutative"]+=1
        continue
    classification["exhausted rank>=6"]+=1
    blocks=[tuple(sorted({i,star[i]})) for i in range(1,r) if i<=star[i]]
    moves=[T[list(bb)].sum(axis=0) for bb in blocks]
    counts=Counter(); found=[]; rejects=[]
    def visit(A,start,chosen):
        dist=np.full(r,-1,np.int32); dist[0]=0; q=[0]
        for j in q:
            for z in np.flatnonzero(A[j]):
                if dist[z]<0:
                    dist[z]=dist[j]+1; q.append(int(z))
        d=int(max(dist))
        if len(q)==r and d<=4:
            counts["d<=4"]+=1<<(len(blocks)-start)
            return
        if len(q)<r:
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
                found.append(([elements[rep[idx[i]]].hex() for h in chosen for i in blocks[h]],
                              B,C,cert(B,C)))
        for j in range(start,len(blocks)):
            visit(A+moves[j],j+1,chosen+(j,))
    visit(np.zeros((r,r),np.int64),0,())
    assert sum(counts.values())==1<<len(blocks)
    print("EXHAUSTED M11/H, |H|",len(H),"degree",m,"rank",r,
          "H generator images (zero-based hex)",[elements[h].hex() for h in hg],
          "subdegrees",np.bincount(lab).tolist(),"transpose blocks",blocks,
          "counts including empty",dict(counts),"DR survivors",found,"rejections",rejects,flush=True)
assert sum(classification.values())==len(classes)
print("All M11 transitive actions classified:",dict(classification),flush=True)
```
