```python
from itertools import permutations
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, prod
import numpy as np

E = 1023
cols = [8 | x for x in range(8)] + [1, 2]
T = E ^ 259
def bits(x):
    return [i for i in range(10) if x >> i & 1]
def xorimage(mask, images):
    out = 0
    for i, v in enumerate(images):
        if mask >> i & 1:
            out ^= v
    return out

rn = []
for S in range(E+1):
    span = {0}
    for i in bits(S):
        span |= {v ^ cols[i] for v in span}
    rn.append(len(span).bit_length()-1)
r = [S.bit_count() + rn[E^S] - 4 for S in range(E+1)]
def closure(S):
    return sum(1 << i for i in range(10) if r[S | (1 << i)] == r[S])
flats = [S for S in range(E+1) if closure(S) == S]
L = closure(5)
assert r[E] == 6 and r[T] == 5 and r[L] == 2 and L & ~T
up = {P: [G for G in flats if G != P and G & P == P] for P in flats}
atoms = {P: [G for G in up[P] if r[G] == r[P]+1] for P in flats}

basis = [cols[i] for i in (0,1,2,4)]
coords = {xorimage(m,basis): m for m in range(16)}
group = []
for images in permutations(cols,4):
    a = [xorimage(coords[x],images) for x in cols]
    if set(a) != set(cols):
        continue
    p = tuple(cols.index(x) for x in a)
    if sum(1 << p[i] for i in bits(T)) == T:
        group.append(p)
orbits = {}
remaining = {F for F in flats if r[F] in (3,4,5)}
while remaining:
    R = min(remaining)
    O = {sum(1 << p[i] for i in bits(R)) for p in group}
    assert O <= remaining
    orbits[R] = O
    remaining -= O
print("flats by rank:", sorted(Counter(r[F] for F in flats).items()),
      "T,L:", T,L,"stabilizer:",len(group))
print("orbit (rank,size): multiplicity", sorted(Counter((r[R],len(O)) for R,O in orbits.items()).items()), flush=True)

# sign is the coefficient of sum x_F in B, not the change in height.
seeds = [(R,m,s,sg) for R in orbits for m in range(1,5)
         for s in range(3) for sg in (-1,1)]
nseed = len(seeds)
seeds += [(-1,0,s,0) for s in (0,1,6)]
height, u = {}, {}
for F in flats:
    u[F] = int(F & L == L)
    h = np.array([m*max(0,(F&T).bit_count()-1) + s*(F==E)
                  - sg*(F in orbits.get(R,())) for R,m,s,sg in seeds])
    height[F] = np.stack((h,h+u[F]),axis=1).ravel()

# q_P[l]: binomial-basis coefficients of the signed inverse Euler
# polynomial on the iterated blowup of the flat center P, after a shift
# of its hyperplane and boundary coefficients. v_P[l] is its normalized
# leading homogeneous part. All polynomial arithmetic below uses Python ints.
def C(x,k):
    return prod(range(x-k+1,x+1)) // (1 if k==0 else prod(range(1,k+1)))
H = 2 + max(int(np.max(abs(h))) for h in height.values()) * 2
ct = np.array([[C(x,k) for x in range(-H,H+1)] for k in range(6)],dtype=object)
pt = np.array([[x**k for x in range(-H,H+1)] for k in range(6)],dtype=object)
q,v = {},{}
for P in reversed(flats[:-1]):
    d = 5-r[P]
    a = height[E]-height[P]+H
    q[P] = [ct[d-l,a-1].copy() for l in range(d+1)]
    v[P] = [pt[d-l,a].copy() for l in range(d+1)]
    for G in up[P]:
        if G == E:
            continue
        c = r[G]-r[P]
        dg = d-c
        diff = height[G]-height[P]+H
        for n in range(dg+1):
            for l in range(c+n+1):
                k = c+n-l
                q[P][l] -= q[G][n]*ct[k,diff]
                v[P][l] -= v[G][n]*pt[k,diff]*comb(d-l,dg-n)
Q = q[0][0].reshape(-1,2)
V = v[0][0].reshape(-1,2)
del q,v
for j,s in enumerate((0,1,6),nseed):
    assert list(Q[j]) == [C(s-1,5),C(s,5)]
    assert list(V[j]) == [s**5,s**5+5*s**4]

# Necessary interval LP projections: the atoms above P partition B\P.
# Their mass lower bounds sum to at most the total. For rank gap 2
# this one constraint is also sufficient on the interval.
cuts = {}
for gap in ("two","higher"):
    dead = np.zeros(nseed,dtype=bool)
    lb = np.zeros(nseed,dtype=np.int64)
    nw = 0
    for P in flats:
        for B in up[P]:
            g = r[B]-r[P]
            if g < 2 or ((g==2) != (gap=="two")):
                continue
            A = [G for G in atoms[P] if G & B == G]
            nw += 1
            base = (height[B]+(len(A)-1)*height[P]-sum(height[G] for G in A))[0:2*nseed:2]
            slope = u[B]+(len(A)-1)*u[P]-sum(u[G] for G in A)
            assert slope in (0,1)
            if slope == 0:
                dead |= base < 0
            else:
                lb = np.maximum(lb,-base)
    cuts[gap] = (dead,lb)
    print(gap,"interval count:",nw)

def restrict(lo,hi,b,k):
    # Intersect with b+k*t >= 0.
    if k > 0:
        lo = max(lo,Fraction(-b,k))
    elif k < 0:
        h = Fraction(-b,k)
        hi = h if hi is None else min(hi,h)
    elif b < 0:
        return None
    return None if hi is not None and lo>hi else (lo,hi)

status = Counter()
byrank = defaultdict(Counter)
examples = defaultdict(list)
opened = []
stats = Counter()
for i,seed in enumerate(seeds[:nseed]):
    R,m,s,sg = seed
    v0,v1 = map(int,V[i])
    q0,q1 = map(int,Q[i])
    row = (seed,(v0,v1-v0),(q0,q1-q0))
    I = restrict(Fraction(0),None,v0-1,v1-v0)
    if I is not None:
        I = restrict(*I,-1-q0,q0-q1)
    if I is None:
        label = "numerically empty"
    else:
        lo,hi = I
        stats["rational numerical intersections"] += 1
        stats["contains t=0"] += int(lo==0)
        stats["unbounded numerical intersection"] += int(hi is None)
        stats["contains an integer before nef tests"] += int(hi is None or -(-lo//1)<=hi)
        row += ((str(lo),str(hi)),)
        for gap in ("two","higher"):
            dead,lb = cuts[gap]
            if dead[i]:
                label = gap+" slope-zero obstruction"
                break
            lo = max(lo,Fraction(int(lb[i])))
            if hi is not None and lo>hi:
                label = gap+" nef starts too late"
                break
        else:
            if hi is not None and -(-lo//1)>hi:
                label = "no integer after cuts"
            else:
                label = "open"
                opened.append((i,str(lo),None if hi is None else str(hi)))
    status[label] += 1
    byrank[r[R]][label] += 1
    if len(examples[label]) < 3:
        examples[label].append(row)
print("rays:",nseed,"status:",dict(status),"details:",dict(stats))
print("by orbit rank:",{k:dict(z) for k,z in byrank.items()})
print("examples (seed=(orbit minimum mask,m,s,Chow sign), (V0,dV),(Q0,dQ), numerical interval):",dict(examples))
if opened:
    import tempfile
    with tempfile.NamedTemporaryFile(dir=".",prefix="pencil-rays-",suffix=".npz",delete=False) as f:
        np.savez_compressed(f, flats=flats, ranks=r, seeds=seeds[:nseed],
                            height=np.stack([height[F][:2*nseed:2] for F in flats]),
                            V=V[:nseed].astype(np.int64),Q=Q[:nseed].astype(np.int64),
                            opened=np.array(opened,dtype=str),L=L)
        print("saved outstanding interval problems:",f.name)
    print("first open:",opened[:8])
```
