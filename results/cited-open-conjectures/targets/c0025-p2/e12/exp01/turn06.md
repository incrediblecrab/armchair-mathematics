```python
import numpy as np
from fractions import Fraction

# Fix the failed orbit test: N_G(<x>) can change x to a different
# generator. Only C_G(x) necessarily preserves the condition (xy)^3=1.
I = np.eye(7, dtype=np.uint8)
pw = 3**np.arange(7)
raw = ((np.arange(2187)[:, None] // pw) % 3).astype(np.uint8)
canonical = np.minimum(np.arange(2187), (2*raw % 3) @ pw)
points = np.flatnonzero((canonical == np.arange(2187)) & (canonical != 0))
pi = np.searchsorted(points, canonical)

def mm(a, b):
    return (a @ b) % 3

def invdet(a):
    v = np.concatenate((a, I), axis=1).astype(int)
    det = 1
    for j in range(7):
        k = j + int(np.flatnonzero(v[j:, j])[0])
        if k != j:
            v[[j, k]] = v[[k, j]]
            det = -det
        p = int(v[j, j])
        det *= p
        v[j] = v[j]*p % 3
        f = v[:, j].copy()
        f[j] = 0
        v = (v-f[:, None]*v[j]) % 3
    return v[:, 7:].astype(np.uint8), det % 3

def inv(a):
    return invdet(a)[0]

def perm(g):
    return pi[mm(raw[points], g.T) @ pw]

def cross(x, y):
    a, u, v = x[0], x[1:4], x[4:]
    b, w, z = y[0], y[1:4], y[4:]
    return np.r_[2*(u@z-v@w), a*w-b*u-np.cross(v,z),
                 b*v-a*z+np.cross(u,w)] % 3

gens = []
for m in (np.roll(np.eye(3, dtype=int), 1, axis=0),
          np.eye(3, dtype=int)+np.array([[0,1,0],[0,0,0],[0,0,0]])):
    g = I.copy()
    g[1:4,1:4], g[4:,4:] = m, (m@m % 3).T
    gens.append(g)
gens.append(2*I[[0,4,5,6,1,2,3]])
E = I.astype(int)
d = np.column_stack([2*cross(E[1], v) for v in E])
gens.append(((E+d+2*d@d) % 3).astype(np.uint8))
ig = [inv(g) for g in gens]

def closure(gg, cap):
    items, seen = [I], {I.tobytes()}
    for h in items:
        for g in gg:
            z = mm(g,h)
            key = z.tobytes()
            if key not in seen:
                seen.add(key)
                items.append(z)
                assert len(items) <= cap
    return np.array(items)

K = closure(gens[:3], 11232)
o = int(pi[1])
pg = [perm(g) for g in gens]
orbit, tr = [o], {o:I}
for i in orbit:
    for g,p in zip(gens,pg):
        j = int(p[i])
        if j not in tr:
            tr[j] = mm(g,tr[i])
            orbit.append(j)
T = np.array([tr[i] for i in orbit])
Ti = np.array([inv(t) for t in T])
G = len(K)*len(T)
assert (len(T),len(K),G) == (378,11232,4245696)

# Distinct G-class representatives and centralizers from turns 4 and 5.
columns = [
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
rep = []
for c in columns:
    g = raw[list(c)].T.copy()
    rep.append((invdet(g)[1]*g) % 3)
central = [4245696,576,5832,72,12,96,96,8,18,162,13,13,5832,72,
           162,18,12,8,7,27,27,27,729]
assert all(G % c == 0 for c in central) and sum(G//c for c in central) == G

x = rep[10]
P = [I]
for _ in range(12):
    P.append(mm(P[-1],x))
P = np.array(P)
assert np.array_equal(mm(P[-1],x),I) and len({p.tobytes() for p in P}) == 13
assert [i for i in orbit if perm(x)[i] == i] == [o]
kx = mm(K,x)
N = K[np.logical_or.reduce([np.all(mm(p,K)==kx,axis=(1,2)) for p in P[1:]])]
assert len(N) == 78 and np.count_nonzero(np.all(kx==mm(x,K),axis=(1,2))) == 13

invol, seen = [rep[1]], {rep[1].tobytes()}
for y in invol:
    for g,gi in zip(gens,ig):
        z = mm(g,mm(y,gi))
        key = z.tobytes()
        if key not in seen:
            seen.add(key)
            invol.append(z)
assert len(invol) == G//central[1]
invol = np.array(invol)
xy = mm(x,invol)
valid = invol[np.all(mm(mm(xy,xy),xy)==I,axis=(1,2))]
remaining = {y.tobytes() for y in valid}
candidates = []
while remaining:
    y = np.frombuffer(min(remaining),dtype=np.uint8).reshape(7,7)
    cy = {a.tobytes() for a in mm(P,mm(y,P[(-np.arange(13)) % 13]))}
    assert len(cy) == 13 and cy <= remaining
    remaining -= cy
    candidates.append(y)
print("Involutions, partners of fixed x, C_G(x)-orbits:",
      len(invol),len(valid),len(candidates),flush=True)

# Build the entire Cayley graph once for PSL2(13) on its projective line.
sx = np.array([(j+1)%13 for j in range(13)]+[13],dtype=np.uint8)
sy = np.array([13]+[(-pow(j,-1,13))%13 for j in range(1,13)]+[0],dtype=np.uint8)
start = np.arange(14,dtype=np.uint8)
elts, ind, edges = [start], {start.tobytes():0}, []
for p in elts:
    row = []
    for s in (sx,sy):
        u = s[p]
        k = u.tobytes()
        if k not in ind:
            ind[k] = len(elts)
            elts.append(u)
        row.append(ind[k])
    edges.append(row)
assert len(edges) == 1092

def embedding(y):
    image = [I]
    for i,row in enumerate(edges):
        for j,s in zip(row,(x,y)):
            v = mm(s,image[i])
            if j == len(image):
                image.append(v)
            elif not np.array_equal(v,image[j]):
                return None
    assert len({g.tobytes() for g in image}) == 1092
    return np.array(image)

subs = {}
for y in candidates:
    H = embedding(y)
    if H is not None:
        key = frozenset(h.tobytes() for h in H)
        assert all(g.tobytes() in key for g in N)
        subs.setdefault(key,(y,H))
assert subs
print("Distinct PSL2(13) subgroups containing P:",len(subs),flush=True)

# Every embedding containing P occurs: PGL2(13) takes the standard
# translation to any prescribed generator of any Sylow 13 of PSL2(13).
# Since N_H(P)=N_G(P), two different such H cannot be G-conjugate.
def transversal(group, subgroup):
    seen, ans = set(), []
    for a in group:
        if a.tobytes() not in seen:
            ans.append(a)
            block = {h.tobytes() for h in mm(a,subgroup)}
            assert block.isdisjoint(seen)
            seen.update(block)
    assert len(seen) == len(group) == len(ans)*len(subgroup)
    return np.array(ans)

U = transversal(K,N)
Ui = np.array([inv(u) for u in U])
L = mm(T[:,None],U[None,:]).reshape(-1,7,7)
Li = mm(Ui[None,:],Ti[:,None]).reshape(-1,7,7)
assert len(L) == G//78 and np.all(mm(L,Li)==I)

# A left N-coset tN is encoded by the least matrix in t(P\{1})t^-1.
def sylkeys(a, ai):
    v = mm(a[:,None],mm(P[None,1:],ai[:,None]))
    w = np.ascontiguousarray(v).reshape(-1,49).view("V49").reshape(len(a),12)
    return np.sort(w,axis=1)[:,0].copy()

nk = np.concatenate([sylkeys(L[j:j+512],Li[j:j+512]) for j in range(0,len(L),512)])
idx = {v.tobytes():i for i,v in enumerate(nk)}
assert len(idx) == len(L)
def node(a, ai):
    return np.fromiter((idx[v.tobytes()] for v in sylkeys(a,ai)),int,count=len(a))

for number,(hs,(y,H)) in enumerate(subs.items(),1):
    B = transversal(H,N)
    Bi = np.array([inv(h) for h in B])
    assert len(B) == 14
    owner = np.full(len(L),-1,dtype=int)
    chosen = []
    for j in range(len(L)):
        if owner[j] >= 0:
            continue
        block = node(mm(L[j],B),mm(Bi,Li[j]))
        assert j in block and len(set(block)) == 14 and np.all(owner[block] < 0)
        owner[block] = len(chosen)
        chosen.append(j)
    assert len(chosen) == 3888 and np.all(owner >= 0)
    A, Ai = L[chosen], Li[chosen]
    fix = []
    e = np.arange(len(A))
    for g in rep:
        act = owner[node(mm(g,A),mm(Ai,inv(g)))]
        assert np.array_equal(np.sort(act),e)
        f = int(np.count_nonzero(act==e))
        assert f == sum(v.tobytes() in hs for v in mm(Ai,mm(g,A)))
        fix.append(f)
    assert sum(f*(G//c) for f,c in zip(fix,central)) == G
    zeros = [(i,c) for i,(f,c) in enumerate(zip(fix,central),1) if f == 0]
    D = sum(G//c for _,c in zeros)
    print("G2(3)/PSL2(13) embedding",number,"degree",len(chosen),
          "x,y ternary columns",(x.T@pw).tolist(),(y.T@pw).tolist())
    print("class-size sum",sum(G//c for c in central),"fixed points by local ID",fix)
    print("zero (ID,centralizer)",zeros,"D",D,"delta",Fraction(D,G),
          "325D-89|G|",325*D-89*G,flush=True)
```
