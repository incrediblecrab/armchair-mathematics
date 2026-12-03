```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
import numpy as np

# Construct split G2(3) by folding the three outer simple roots of D4.
# The vector module has hyperbolic basis e1,...,e4,f1,...,f4.
G = 3**6 * (3**6 - 1) * (3**2 - 1)
I = np.eye(8, dtype=np.uint8)
swap = np.array([4,5,6,7,0,1,2,3])

def mul(a,b):
    return (a @ b) % 3

def inv(a):
    return a.swapaxes(-1,-2)[...,swap,:][...,:,swap]

def root(i,j):
    x = I.copy()
    x[i,j], x[j^4,i^4] = 1,2
    return x

outer = mul(mul(root(0,1),root(2,3)),root(2,7))
inner = root(1,2)
gens = [outer,inner,outer.T.copy(),inner.T.copy()]
assert all(np.array_equal(mul(inv(g),g),I) for g in gens)

powers = 3**np.arange(8,dtype=np.int32)
V = ((np.arange(6561)[:,None] // powers) % 3).astype(np.uint8)
def code(v):
    return v @ powers
canon = np.minimum(np.arange(6561),code((2*V)%3))
def perm(g):
    return canon[code(mul(V,g.T))]
def move(x,p):
    return tuple(sorted(int(p[k]) for k in x))

# The fixed nonsingular vector is e4-f4. Its perpendicular is the
# 7-dimensional G2 module. Compute the three projective orbits there.
in7 = V[:,3] == V[:,7]
isline = (np.arange(6561) == canon) & (np.arange(6561) != 0) & in7
norm = np.sum(V[:,:4]*V[:,4:],axis=1) % 3
lines = [np.flatnonzero(isline & (norm==a)) for a in range(3)]
assert sorted(map(len,lines)) == [351,364,378]

def closure(gg):
    mats = [I]
    ix = {I.tobytes():0}
    for a in mats:
        for g in gg:
            b = mul(g,a)
            k = b.tobytes()
            if k not in ix:
                ix[k] = len(mats)
                mats.append(b)
    return np.stack(mats),ix

def order(a):
    b = I
    for o in range(1,130):
        b = mul(b,a)
        if np.array_equal(b,I):
            return o
    raise ArithmeticError("unexpected element order")

pp = [perm(g) for g in gens]
results = []
def fusion_experiment(title,base):
    # A matrix carrying the base object to every point of the orbit.
    trans = {base:I}
    points = [base]
    for x in points:
        for p,g in zip(pp,gens):
            y = move(x,p)
            if y not in trans:
                trans[y] = mul(g,trans[x])
                points.append(y)
    n = len(points)
    assert G % n == 0
    hsize = G//n

    # Schreier generators for the actual stabilizer, not an abstract
    # subgroup of the same isomorphism type.
    hg = []
    H,ix = closure(hg)
    for x in points:
        for p,g in zip(pp,gens):
            y = move(x,p)
            h = mul(inv(trans[y]),mul(g,trans[x]))
            if h.tobytes() not in ix:
                hg.append(h)
                H,ix = closure(hg)
                assert hsize % len(H) == 0
        if len(H) == hsize:
            break
    assert len(H) == hsize
    hp = [perm(h) for h in hg]

    adj = []
    for h in hg:
        z = mul(inv(h),mul(H,h))
        adj.append([ix[a.tobytes()] for a in z])
    lab = [-1]*hsize
    classes = []
    for i in range(hsize):
        if lab[i] >= 0:
            continue
        j = len(classes)
        todo = [i]
        lab[i] = j
        for a in todo:
            for p in adj:
                b = p[a]
                if lab[b] < 0:
                    lab[b] = j
                    todo.append(b)
        classes.append(todo)
    ch = [hsize//len(c) for c in classes]
    lab = np.array(lab)

    # Count transporters separately on each double coset HgH.
    # An intersection element z in H cap gHg^-1 gives the class pair
    # (z, g^-1 z g), weighted by its two H-centralizers / intersection size.
    transport = defaultdict(Q)
    remaining = set(points)
    rank = 0
    while remaining:
        x = min(remaining)
        remaining.remove(x)
        orbit = [x]
        for y in orbit:
            for p in hp:
                z = move(y,p)
                if z in remaining:
                    remaining.remove(z)
                    orbit.append(z)
        rank += 1
        images = mul(H,V[list(x)].T).transpose(0,2,1)
        keys = np.sort(canon[code(images)],axis=1)
        hit = np.flatnonzero(np.all(keys==np.asarray(x),axis=1))
        assert len(hit)*len(orbit) == hsize
        g = trans[x]
        conj = mul(inv(g),mul(H[hit],g))
        pairs = Counter(zip(map(int,lab[hit]),(int(lab[ix[a.tobytes()]]) for a in conj)))
        for (i,j),count in pairs.items():
            transport[i,j] += Q(count*ch[i]*ch[j],len(hit))

    unused = set(range(len(classes)))
    image = Counter()
    covered = Q(0)
    fixedhist = Counter()
    while unused:
        a = min(unused)
        same = {b for b in range(len(classes)) if transport[a,b]}
        cg = transport[a,a]
        assert cg.denominator == 1 and same <= unused
        assert all(transport[b,d] == cg for b in same for d in same)
        unused -= same
        cg = int(cg)
        rep = H[classes[a][0]]
        o = order(rep)
        assert all(order(H[classes[b][0]])==o for b in same)
        fixed = sum(Q(cg,ch[b]) for b in same)
        assert fixed.denominator == 1 and 0 < fixed <= n
        covered += Q(1,cg)
        fixedhist[int(fixed)] += sum(len(classes[b]) for b in same)
        p = perm(rep)
        sig = tuple(int(np.count_nonzero(p[L]==L)) for L in lines)
        image[o,cg,sig] += 1
    delta = 1-covered
    assert delta == 1-sum(Q(count,f*hsize) for f,count in fixedhist.items())
    D = delta*G
    assert D.denominator == 1
    print(title,"degree",n,"|H|",hsize,"rank",rank,
          "H classes",len(classes),"parent classes met",sum(image.values()),
          "D",int(D),"delta",delta,"margin",325*int(D)-89*G,flush=True)
    results.append(image)

for a,L in enumerate(lines):
    fusion_experiment("G2(3) norm-"+str(a)+" lines",(int(L[0]),))

# The split torus C2^2 and a longest Weyl representative generate an
# elementary abelian 2^3. Its seven common eigenlines form a frame.
# Compute the actual setwise frame stabilizer by the same coset algorithm.
def weyl(x):
    return mul(x,mul(inv(x.T),x))
s,t = weyl(outer),weyl(inner)
st = mul(s,t)
w0 = mul(st,mul(st,st))
E = [mul(s,s),mul(t,t),w0]
assert len(closure(E)[0]) == 8
frame_mask = isline.copy()
for e in E:
    frame_mask &= perm(e)==np.arange(6561)
frame = tuple(map(int,np.flatnonzero(frame_mask)))
print("Frame length",len(frame),flush=True)
if len(frame)==7:
    fusion_experiment("G2(3) elementary-abelian eigenframe",frame)

# Check whether the verified fusions already witness the entire parent
# class table. Equal signatures need not imply conjugacy: use maxima,
# never sums, across distinct stabilizers.
witness = Counter()
for image in results:
    witness |= image
witness_mass = sum(Q(m,c) for (o,c,sig),m in witness.items())
assert witness_mass <= 1
print("Witnessed parent mass",witness_mass,"unresolved",1-witness_mass,flush=True)
if witness_mass==1:
    ordinary = Counter()
    for (o,c,sig),m in witness.items():
        ordinary[o,c] += m
    print("Complete parent (order,centralizer):multiplicity",sorted(ordinary.items()),flush=True)
else:
    print("Verified parent signature lower counts",sorted(witness.items()),flush=True)

# Additional rigorous screens using the independently computed semisimple
# masses. If the semisimple part cannot enter H, neither can the element.
sm = {1:Q(729,5824),2:Q(9,64),4:Q(3,16),7:Q(1,7),8:Q(1,4),13:Q(2,13)}
assert sum(sm.values())==1
for title,absent in [("all H with neither 7 nor 13",[7,13]),
                     ("PSL2(13): tori of orders 6 and 7",[4,8]),
                     ("Ree PSL2(8):3: elementary abelian Sylow 2",[4,8,13])]:
    lo = sum(sm[o] for o in absent)
    print(title,"delta >=",lo,"integer margin >=",325*G*lo-89*G,flush=True)
```
