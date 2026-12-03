```python
from collections import Counter
from itertools import combinations
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Co2: finish the 284-fixed-line involution by testing a specified h in H,
# and test inversion for every order-four element of an odd-index subgroup.
E = bytes(range(24))
ORDER = 42305421312000
def pts(w): return [i for i in E if w >> i & 1]
def tab(p): return bytes.maketrans(E, p)
def inv(p):
    q = bytearray(24)
    for i,j in enumerate(p): q[j] = i
    return bytes(q)
def img(w,p): return sum(1 << p[i] for i in pts(w))
def pg(gs): return PermutationGroup([Permutation(list(g)) for g in gs])

code = {0}
poly = sum(1 << i for i in (0,1,5,6,7,9,11))
for i in range(12):
    b = (poly << i) | (1 << 23)
    code.update([w ^ b for w in code])
octs = sorted(w for w in code if w.bit_count()==8)
o = octs[0]
outside = pts(((1<<24)-1)^o)
planes = {}
for w in octs:
    if (w&o).bit_count()==4: planes.setdefault(w&o,[]).append(w&~o)
def direction(i,j):
    s = (1<<i)|(1<<j)
    return tuple(k for k,B in planes.items() if any(t&s==s for t in B))
d = direction(*outside[:2])
u = list(E)
for i in outside:
    u[i], = [j for j in outside if i!=j and direction(i,j)==d]
m24 = [bytes([(i+1)%23 for i in range(23)]+[23]),
       bytes([23]+[(-pow(i,-1,23))%23 for i in range(1,23)]+[0]), bytes(u)]
reps = {(0,1):E}
todo = [(0,1)]
gs = []
G = pg([E])
for p in todo:
    for g in m24:
        q = tuple(sorted(g[j] for j in p))
        t = reps[p].translate(tab(g))
        if q not in reps:
            reps[q] = t
            todo.append(q)
        else:
            h = t.translate(tab(inv(reps[q])))
            if not G.contains(Permutation(list(h))):
                gs.append(h)
                G = pg(gs)
    if G.order()==887040: break
assert G.order()==887040
span = {0}
sg = []
for w in sorted(code):
    if w&3 or w in span: continue
    sg.append(w)
    span.update([x^w for x in span])
assert len(span)==1024 and ORDER//(887040*1024)==46575
def signs(w): return np.array([1-2*(w>>i&1) for i in E],dtype=np.int8)
def signed(g):
    M = np.zeros((24,24),dtype=np.int8)
    M[list(g),list(E)] = 1 if g[0]==0 else -1
    return M
tets = [pts(15)] + [pts(w^15) for w in octs if w&15==15]
assert sorted(sum(tets,[]))==list(E)
S = 2*np.eye(24,dtype=np.int16)
for j,T in enumerate(tets):
    S[np.ix_(T,T)] -= 1
    if j==1: S[T] *= -1
assert np.array_equal(S@S,4*np.eye(24,dtype=np.int16))
v = np.array([4,-4]+[0]*22,dtype=np.int16)
assert np.array_equal(S@v,2*v)
assert all(np.array_equal(signed(g)@v,v) for g in gs)

# The 77 weight-16 sign changes in the monomial orbit have 284 fixed lines.
w0 = min(w for w in span if w.bit_count()==16)
alpha = np.diag(8*signs(w0)).astype(np.int8)
ak = alpha.tobytes()
seen = {ak}
front = [ak]
perms = [list(inv(g)) for g in gs]
sm = [np.outer(signs(w),signs(w)) for w in sg]
while front:
    nxt = []
    def add(W):
        for r in np.ascontiguousarray(W):
            k = r.tobytes()
            if k not in seen:
                seen.add(k)
                nxt.append(k)
    for lo in range(0,len(front),128):
        M = np.frombuffer(b"".join(front[lo:lo+128]),np.int8).reshape(-1,24,24)
        for p in perms: add(M[:,p,:][:,:,p])
        for z in sm: add(M*z)
        Y = (S@M.astype(np.int16))@S
        assert np.all(Y%4==0) and np.max(np.abs(Y))<=32
        add((Y//4).astype(np.int8))
    assert len(seen)<=150000,("orbit exceeded bounded workspace",len(seen))
    front = nxt
print("Co2 284-fixed-line class size",len(seen),"centralizer",ORDER//len(seen),
      "alpha sign support",pts(w0),flush=True)
assert ORDER%len(seen)==0
for wt in (8,12,16):
    w = min(x for x in span if x.bit_count()==wt)
    z = signs(w)
    c = 0
    batch = []
    def count(keys):
        M=np.frombuffer(b"".join(keys),np.int8).reshape(-1,24,24)
        return sum(t.tobytes() in seen for t in M*z)
    for key in seen:
        batch.append(key)
        if len(batch)==256:
            c+=count(batch); batch=[]
    if batch: c+=count(batch)
    print("Co2 284-fixed alpha; diagonal h, weight",wt,"support",pts(w),
          "fixed lines",{8:140,12:52,16:284}[wt],"exact k(h)",c,flush=True)

# Every order-four element of Co2 is conjugate into 2^10:(M22:2).
# Compute the conjugacy classes in that subgroup that have exact order four.
gt = list(map(tab,gs))
gi = list(map(inv,gs))
q = [E]; group = {E}
for p in q:
    for t in gt:
        h = p.translate(t)
        if h not in group: group.add(h); q.append(h)
assert len(group)==887040
left = set()
for p in q:
    t = p.translate(tab(p))
    if t.translate(tab(t))==E: left.add(p)
summary = Counter()
misses = []
while left:
    p = min(left)
    p2 = p.translate(tab(p))
    pt = tab(p)
    pi = inv(p)
    rep = {p:E}; orbit = [p]; left.remove(p)
    for a in orbit:
        at = tab(a)
        for t,h in zip(gt,gi):
            b = h.translate(at).translate(t)
            if b in left:
                left.remove(b); orbit.append(b); rep[b]=rep[a].translate(t)
    want = 887040//len(orbit)
    if p==E: continue
    if pi not in rep:
        reverse = None
    else:
        reverse = inv(rep[pi])
        assert p.translate(tab(reverse))==reverse.translate(tab(pi)) or (
            pi.translate(tab(reverse))==reverse.translate(pt))
        assert inv(reverse).translate(tab(pi)).translate(tab(reverse))==p
    cg = []; H = pg([E])
    for a in q:
        if a.translate(pt)==p.translate(tab(a)) and not H.contains(Permutation(list(a))):
            cg.append(a); H=pg(cg)
            if H.order()==want: break
    assert H.order()==want
    admissible = set()
    for w in span:
        y = w ^ img(w,p)
        if y==img(y,p2) and (p2!=E or y): admissible.add(w)
    shifts = [x^img(x,p) for x in sg]
    maps = [{x:img(x,g) for x in admissible} for g in cg]
    remaining=admissible.copy()
    stats=Counter()
    while remaining:
        w=min(remaining); remaining.remove(w); front=[w]
        for x in front:
            for y in [x^s for s in shifts]+[D[x] for D in maps]:
                if y in remaining: remaining.remove(y); front.append(y)
        inverse_label = None if reverse is None else img(img(w,pi),reverse)
        passes = inverse_label in front
        stats[passes]+=1
        summary[passes]+=1
        if not passes:
            misses.append((p.hex(),hex(w),len(orbit)*len(front)))
    print("Co2 monomial order-4 classes over projection of order",
          2 if p2==E else 4,"projection class size",len(orbit),
          "inverse fused / not proved",stats[True],stats[False],flush=True)
print("Co2 monomial order-four census:",dict(summary),"unfused lifts",misses,flush=True)
```
