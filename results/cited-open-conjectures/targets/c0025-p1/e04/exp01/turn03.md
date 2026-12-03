```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, lcm
import random
import numpy as np

# Rebuild the Tits group without CTblLib. The short-root ideal in the
# characteristic-two F4 adjoint module has 24 root vectors and two coroots.
rng = random.Random(224)
orderG = 17971200
target = Fraction(89, 325)
def vec(i, a):
    return tuple(a * (i == j) for j in range(4))
def add(x, y, k=1):
    return tuple(a+k*b for a,b in zip(x,y))
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
short = sorted({vec(i,s) for i in range(4) for s in (-2,2)} |
               set(product((-1,1), repeat=4)))
roots = set(short) | {add(vec(i,s),vec(j,t)) for i,j in combinations(range(4),2)
                     for s,t in product((-2,2),repeat=2)}
pos = {r:i for i,r in enumerate(short)}
simple = [(0,2,-2,0),(0,0,2,-2),(0,0,0,2),(1,-1,-1,-1)]
I = tuple(1 << i for i in range(26))
def rootgen(i, sign):
    r = tuple(sign*a for a in simple[i])
    cols = list(I)
    for j,s in enumerate(short):
        if s == tuple(-a for a in r):
            cols[j] ^= (1<<pos[r]) | (1<<(24+i-2))
            continue
        p = 0
        while add(s,r,-p-1) in roots:
            p += 1
        k = 1
        while (v := add(s,r,k)) in roots:
            if comb(p+k,k) % 2:
                cols[j] ^= 1<<pos[v]
            k += 1
    for j,h in enumerate(simple[2:],24):
        if (2*dot(r,h)//dot(h,h)) % 2:
            cols[j] ^= 1<<pos[r]
    return tuple(cols)
def apply(A,v):
    y = 0
    while v:
        t = v & -v
        y ^= A[t.bit_length()-1]
        v -= t
    return y
def mul(A,B):
    return tuple(apply(A,v) for v in B)
def smallorder(A):
    B = A
    for n in range(1,21):
        if B == I:
            return n
        B = mul(A,B)
    raise ValueError("unexpected local element order")

xp = [rootgen(i,1) for i in range(4)]
xm = [rootgen(i,-1) for i in range(4)]
assert all(mul(a,a)==I for a in xp+xm)
# The exceptional graph endomorphism over F2 interchanges nodes 1,4
# and nodes 2,3. Compute its fixed subgroup in the middle B2 exactly.
mid = [xp[1],xp[2],xm[1],xm[2]]
aut = {I:I}
queue = [I]
for x in queue:
    for j,a in enumerate(mid):
        y = mul(a,x)
        sy = mul(mid[j^1],aut[x])
        if y not in aut:
            aut[y] = sy
            queue.append(y)
        else:
            assert sy == aut[y]
fixed = [x for x in queue if x == aut[x]]
assert (len(queue),len(fixed)) == (720,20)
a = mul(xp[0],xp[3])
b = mul(a,mul(xm[0],xm[3]))
c = next(x for x in fixed if smallorder(x)==4)
d = next(x for x in fixed if smallorder(x)==5)
assert smallorder(a)==2 and smallorder(b)==3
fold = [a,b,c,d]
points = [1<<pos[(2,0,0,0)]]
number = {points[0]:0}
for v in points:
    for x in fold:
        w = apply(x,v)
        if w not in number:
            number[w] = len(points)
            points.append(w)
    assert len(points) <= 2925
n = len(points)
assert n in (1755,2925)
outer = [np.array([number[apply(x,v)] for v in points],dtype=np.uint16)
         for x in fold]
e = np.arange(n,dtype=np.uint16)
def inv(x):
    return np.argsort(x).astype(np.uint16)
# Odd-order elements and all their conjugates lie in the derived group.
gens = [outer[1],outer[3]]
for j in range(6):
    w = e
    for _ in range(24):
        w = rng.choice(outer)[w]
    gens.append(w[outer[(1,3)[j%2]][inv(w)]])
T = [None]*n
T[0] = e
orbit = [0]
for i in orbit:
    for g in gens:
        j = int(g[i])
        if T[j] is None:
            T[j] = g[T[i]]
            orbit.append(j)
assert len(orbit)==n
T = np.stack(T)
Ti = np.argsort(T,axis=1).astype(np.uint16)
hsize = orderG//n
hgens, pool, idx = [], [e], {e.tobytes():0}
for _ in range(250):
    if len(pool)==hsize:
        break
    i, g = rng.randrange(n), rng.choice(gens)
    h = Ti[g[i]][g[T[i]]]
    assert h[0]==0
    if h.tobytes() in idx:
        continue
    hgens.append(h)
    pool, idx = [e], {e.tobytes():0}
    for x in pool:
        for s in hgens:
            y = s[x]
            k = y.tobytes()
            if k not in idx:
                idx[k] = len(pool)
                pool.append(y)
        assert len(pool)<=hsize
assert len(pool)*n==orderG
P = np.stack(pool)
del pool
print("Certified group order, point degree, stabilizer order:",orderG,n,len(P),flush=True)

# Enumerate stabilizer conjugacy classes by actual conjugation.
hg = [(g,inv(g)) for g in hgens]
seen = np.zeros(hsize,dtype=bool)
preps = []
for j in range(hsize):
    if seen[j]:
        continue
    seen[j] = True
    block = [j]
    for k in block:
        for g,gi in hg:
            z = idx[g[P[k][gi]].tobytes()]
            if not seen[z]:
                seen[z] = True
                block.append(z)
    preps.append((j,hsize//len(block)))
del idx

# A base lets us count exact G-conjugators: t_i h conjugates x to y
# iff t_i h x and y t_i h agree on every base point.
base = [0]
remain = np.arange(hsize)
while len(remain)>1:
    probe = rng.sample(range(1,n),min(64,n-1))
    pt = min(probe,key=lambda u:np.count_nonzero(P[remain,u]==u))
    if np.all(P[remain,pt]==pt):
        pt = int(np.flatnonzero(P[remain[1]]!=e)[0])
    base.append(pt)
    remain = remain[P[remain,pt]==pt]
suborbits = []
unused = set(range(n))
while unused:
    o = list(map(int,np.unique(P[:,min(unused)])))
    suborbits.append(o)
    unused.difference_update(o)
subdeg = np.zeros(n,dtype=int)
for o in suborbits:
    subdeg[o] = len(o)
def rebase(x):
    s = np.argmax(subdeg[Ti[e,x]])
    return Ti[s][x[T[s]]]
def conjugators(x,y,exist=False):
    col = P[:,x[0]]
    perm = np.argsort(col)
    sortedcol = col[perm]
    dest = Ti[e,y]
    left = np.searchsorted(sortedcol,dest,side="left")
    lens = np.searchsorted(sortedcol,dest,side="right")-left
    total = 0
    for k in range(0,n,96):
        counts = lens[k:k+96]
        if not counts.any():
            continue
        i = np.repeat(np.arange(k,k+len(counts)),counts)
        offsets = left[k:k+96]-(np.cumsum(counts)-counts)
        h = perm[np.repeat(offsets,counts)+np.arange(len(i))]
        for pt in base[1:]:
            good = T[i,P[h,x[pt]]] == y[T[i,P[h,pt]]]
            i,h = i[good],h[good]
            if not len(h):
                break
        if exist and len(h):
            return True
        total += len(h)
    return total
def cyclekey(x):
    perm = x.tolist()
    used = bytearray(n)
    counts = Counter()
    for i in range(n):
        if not used[i]:
            j,length = i,0
            while not used[j]:
                used[j] = 1
                j,length = perm[j],length+1
            counts[length] += 1
    return tuple(sorted(counts.items()))

amb = []
buckets = defaultdict(list)
covered = 0
def fuse(x):
    global covered
    key = cyclekey(x)
    x = rebase(x)
    for j in buckets[key]:
        if conjugators(x,amb[j][0],exist=True):
            return j
    m = lcm(*(k for k,_ in key))
    c = orderG if m==1 else conjugators(x,x)
    assert c and orderG%c==0 and c%m==0
    j = len(amb)
    buckets[key].append(j)
    amb.append((x,m,c))
    covered += orderG//c
    assert covered<=orderG
    return j
pimage, hrows = set(), []
for j,ch in preps:
    z = fuse(P[j])
    pimage.add(z)
    _,m,cg = amb[z]
    assert cg%ch==0
    hrows.append((m,ch))
print("Parabolic classes, image size, covered ambient elements:",len(preps),len(pimage),covered,flush=True)
for trials in range(1000):
    if covered==orderG:
        break
    x = T[rng.randrange(n)][P[rng.randrange(hsize)]]
    fuse(x)
assert covered==orderG, (covered,orderG)
print("Complete ambient table:",len(amb),"classes;",trials,"random draws",flush=True)

# Recover the dual parabolic from the generalized octagon. Collinear
# neighbors form the smallest nontrivial suborbit. A point, a neighbor
# and their common neighbors give exactly the line through the pair.
neighbors = min((o for o in suborbits if len(o)>1),key=len)
j = neighbors[0]
line = tuple(sorted({0,j} | (set(neighbors)&set(map(int,T[j,neighbors])))))
lines = [line]
known = {line}
for row in lines:
    for g in gens:
        z = tuple(sorted(int(g[i]) for i in row))
        if z not in known:
            known.add(z)
            lines.append(z)
    assert len(lines)<=2925
assert {n,len(lines)}=={1755,2925}
lines = np.array(lines,dtype=np.uint16)
counts = Counter()
D1 = D2 = 0
for j,(x,m,c) in enumerate(amb):
    f1 = int(np.count_nonzero(x==e))
    f2 = int(np.count_nonzero(np.all(np.sort(x[lines],axis=1)==lines,axis=1)))
    assert bool(f1)==(j in pimage)
    counts[m,c,f1,f2] += 1
    D1 += (not f1)*(orderG//c)
    D2 += (not f2)*(orderG//c)
for degree,D in ((n,D1),(len(lines),D2)):
    print("Coset degree",degree,"D",D,"delta",Fraction(D,orderG),
          "gap",Fraction(D,orderG)-target)
print("Ambient (order,centralizer,fix on degree %s,fix on degree %s,multiplicity):" % (n,len(lines)))
print(sorted((*k,v) for k,v in counts.items()))
print("Parabolic H class table (order,centralizer,multiplicity):",
      sorted((*k,v) for k,v in Counter(hrows).items()))
```
