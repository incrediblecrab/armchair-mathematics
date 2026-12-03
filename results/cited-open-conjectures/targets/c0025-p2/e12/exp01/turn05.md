```python
from fractions import Fraction
from itertools import product
import numpy as np

# Complete the degree-3888 G2(3)/PSL2(13) test. Enumerate *all* embeddings
# containing one fixed Sylow 13, rather than assuming a subgroup fusion.
pw = 3**np.arange(7)
raw = ((np.arange(2187)[:, None] // pw) % 3).astype(np.uint8)
neg = (2*raw % 3) @ pw
can = np.minimum(np.arange(2187), neg)
points = np.flatnonzero((can == np.arange(2187)) & (can != 0))
pi = np.searchsorted(points, can)
I = np.eye(7, dtype=np.uint8)
def mm(a,b):
    return (a @ b) % 3
def perm(a):
    return pi[mm(raw[points],a.T) @ pw].astype(np.uint16)
def inverse(a):
    v = np.concatenate((a,I),axis=1).astype(int)
    det = 1
    for j in range(7):
        k = j + int(np.flatnonzero(v[j:,j] % 3)[0])
        if k != j:
            v[[j,k]] = v[[k,j]]
            det = -det
        p = int(v[j,j])
        det *= p
        v[j] = v[j]*p % 3
        f = v[:,j].copy()
        f[j] = 0
        v = (v-f[:,None]*v[j]) % 3
    return v[:,7:].astype(np.uint8), det % 3
def lift(cols):
    g = raw[list(cols)].T.copy()
    _,det = inverse(g)
    return (det*g) % 3
def cross(x,y):
    a,u,v = x[0],x[1:4],x[4:]
    b,w,z = y[0],y[1:4],y[4:]
    return np.r_[2*(u@z-v@w), a*w-b*u-np.cross(v,z),
                 b*v-a*z+np.cross(u,w)] % 3
gens = []
for m in (np.roll(np.eye(3,dtype=int),1,axis=0),
          np.eye(3,dtype=int)+np.array([[0,1,0],[0,0,0],[0,0,0]])):
    g = I.copy()
    g[1:4,1:4],g[4:,4:] = m,(m@m%3).T
    gens.append(g)
gens.append(2*I[[0,4,5,6,1,2,3]])
E = I.astype(int)
d = np.column_stack([2*cross(E[1],v) for v in E])
gens.append(((E+d+2*d@d)%3).astype(np.uint8))
ig = [inverse(g)[0] for g in gens]
assert all(inverse(g)[1]==1 for g in gens)

def closure(gg, cap):
    todo, seen = [I], {I.tobytes()}
    for h in todo:
        for s in gg:
            k = mm(s,h)
            ky = k.tobytes()
            if ky not in seen:
                seen.add(ky)
                todo.append(k)
                if len(seen)>cap:
                    return None
    return np.array(todo)

H0 = closure(gens[:3],11232)
assert H0 is not None and len(H0)==11232
gg = [perm(g) for g in gens]
o = int(pi[1])
orb, ts = [o], {o:I}
for i in orb:
    for s,p in zip(gens,gg):
        k = int(p[i])
        if k not in ts:
            ts[k] = mm(s,ts[i])
            orb.append(k)
T = np.array([ts[i] for i in orb])
Ti = np.array([inverse(t)[0] for t in T])
hset = {a.tobytes() for a in H0}
for s,p in zip(gens,gg):
    for i in orb:
        assert mm(inverse(ts[int(p[i])])[0],mm(s,ts[i])).tobytes() in hset
G = len(H0)*len(orb)
assert G==4245696

# The Turn 4 distinct class representatives, in the same ternary column encoding.
cc = [
(1,3,9,27,81,243,729),(1,3,18,54,81,486,1458),
(1,3,36,27,81,243,1215),(1,3,72,54,81,486,1701),
(1,81,243,1215,3,36,27),(1,3,27,18,81,729,486),
(1,81,729,486,3,27,18),(1,162,486,1215,6,72,27),
(1,81,567,1863,12,72,54),(1,12,36,27,81,405,1296),
(1,9,30,3,243,729,1539),(1,9,60,57,243,810,891),
(4,3,1467,270,88,243,729),(4,3,747,540,88,486,1458),
(4,3,2007,270,88,243,972),(4,3,1017,540,88,486,1944),
(4,88,243,729,3,1467,270),(4,167,486,729,6,747,270),
(4,88,410,729,1470,1467,270),(4,1470,1467,270,88,410,729),
(4,1467,546,543,243,817,896),(4,1467,543,273,243,896,1625),
(4,3,1473,270,331,243,729)]
reps = [lift(c) for c in cc]
def matorder(g):
    h = I
    for n in range(1,50):
        h = mm(g,h)
        if np.array_equal(h,I):
            return n
    raise AssertionError("unexpected order")
orders = [matorder(g) for g in reps]

# For g and every t in the transversal, count h in H0 satisfying
# (t^-1 g t)h = hg by matching all seven columns. This recomputes |C_G(g)|.
hcols = H0.transpose(0,2,1) @ pw
support, idx = np.unique(hcols, return_inverse=True)
idx = idx.reshape(hcols.shape)
central = []
for g in reps:
    right = mm(H0,g).transpose(0,2,1) @ pw
    z = mm(Ti,mm(g,T))
    acts = mm(raw[support],z.transpose(0,2,1)) @ pw
    c = 0
    for a in acts:
        mask = a[idx[:,1]] == right[:,1]
        cand = np.flatnonzero(mask)
        c += int(np.count_nonzero(np.all(a[idx[cand]]==right[cand],axis=1)))
    central.append(c)
assert all(G%c==0 for c in central) and sum(G//c for c in central)==G
print("G order, centralizers and class-size sum:",G,central,sum(G//c for c in central),
      flush=True)

x = reps[10]
assert orders[10]==13
P = [I]
for j in range(12):
    P.append(mm(P[-1],x))
# The 13-element fixes only one norm-two point, so its normalizer lies in H0.
fixed = [i for i in orb if perm(x)[i]==i]
assert fixed==[o]
hx = mm(H0,x)
normal = np.zeros(len(H0),dtype=bool)
for p in P[1:]:
    normal |= np.all(mm(p,H0)==hx,axis=(1,2))
N = H0[normal]
Ni = np.array([inverse(n)[0] for n in N])
assert len(N)==78
# All involutions are in the single class of representative 2.
invclass, seen = [reps[1]], {reps[1].tobytes()}
for y in invclass:
    for s,si in zip(gens,ig):
        z = mm(s,mm(y,si))
        k = z.tobytes()
        if k not in seen:
            seen.add(k)
            invclass.append(z)
assert len(invclass)==G//central[1]
yy = np.array(invclass)
xy = mm(x,yy)
valid = yy[np.all(mm(mm(xy,xy),xy)==I,axis=(1,2))]
remaining = {y.tobytes() for y in valid}
candidates = []
while remaining:
    y = np.frombuffer(min(remaining),dtype=np.uint8).reshape(7,7)
    ky = {a.tobytes() for a in mm(N,mm(y,Ni))}
    assert ky <= remaining
    remaining -= ky
    candidates.append((y,len(ky)))
print("involutions, (xy)^3=1 partners, normalizer orbit sizes:",
      len(yy),len(valid),[n for _,n in candidates],flush=True)

# The standard generators on P^1(F13) are X:z->z+1 and Y:z->-1/z.
# A Cayley-table check certifies the isomorphism, not just the subgroup order.
sx = np.array([(j+1)%13 for j in range(13)]+[13],dtype=np.uint8)
sy = np.array([13]+[(-pow(j,-1,13))%13 for j in range(1,13)]+[0],dtype=np.uint8)
def check_L2(y):
    start = np.arange(14,dtype=np.uint8)
    todo, ids, mats = [start],{start.tobytes():0},[I]
    for i,p in enumerate(todo):
        for r,s in ((sx,x),(sy,y)):
            u,a = r[p],mm(s,mats[i])
            k = u.tobytes()
            if k not in ids:
                ids[k] = len(todo)
                todo.append(u)
                mats.append(a)
            elif not np.array_equal(a,mats[ids[k]]):
                return False
    return len(mats)==1092 and len({m.tobytes() for m in mats})==1092

subs = []
for y,n in candidates:
    if any(y.tobytes() in ss for _,ss in subs):
        continue
    if not check_L2(y):
        continue
    h = closure([x,y],1092)
    assert h is not None and len(h)==1092
    ss = {k.tobytes() for k in h}
    assert all(k.tobytes() in ss for k in N)
    subs.append((y,ss))
assert subs
print("distinct PSL2(13) subgroups containing the chosen 13:",len(subs),flush=True)

for si,(y,ss) in enumerate(subs,1):
    smallgens = [perm(x),perm(y)]
    remain = set(range(len(points)))
    suborbits = []
    while remain:
        j = min(remain)
        todo = [j]
        remain.remove(j)
        for k in todo:
            for p in smallgens:
                w = int(p[k])
                if w in remain:
                    remain.remove(w)
                    todo.append(w)
        suborbits.append(tuple(sorted(todo)))
    # An H-invariant subset with G-orbit 3888 has stabilizer exactly H.
    action = None
    for v in sorted(suborbits,key=lambda v:(len(v),v)):
        base = np.array(v,dtype=np.uint16)
        items, keys = [base],{base.tobytes()}
        for s in items:
            for p in gg:
                t = np.sort(p[s])
                k = t.tobytes()
                if k not in keys:
                    keys.add(k)
                    items.append(t)
        if len(items)==G//1092:
            action = np.array(items)
            break
    assert action is not None and len(action)==3888
    fixes = []
    for g in reps:
        t = np.sort(perm(g)[action],axis=1)
        fixes.append(int(np.count_nonzero(np.all(t==action,axis=1))))
    assert sum(f*(G//c) for f,c in zip(fixes,central))==G
    zz = [(j,o,c) for j,(o,c,f) in enumerate(zip(orders,central,fixes),1) if f==0]
    D = sum(G//c for _,_,c in zz)
    print("G2(3)/PSL2(13)",si,"degree",len(action),"x,y ternary columns",
          (x.T@pw).tolist(),(y.T@pw).tolist(),"defining subset size",action.shape[1])
    print("fixes by local class ID:",fixes)
    print("zero (ID,order,centralizer)",zz,"D",D,"delta",Fraction(D,G),
          "325D-89|G|",325*D-89*G)
```
