```python
from math import comb
from itertools import permutations, combinations
from functools import lru_cache
import numpy as np

pc = int.bit_count
def S(d, k):
    return sum(comb(d, j) for j in range(min(d, k)+1))
def I(m, t):
    d = m - (m-t)%2
    return (1 << (m-d))*S(d, (d-t)//2)
def bits(m):
    while m:
        v = m & -m
        yield v.bit_length()-1
        m ^= v

P = max(I(m,2)*I(36-m,6) for m in range(2,31))
assert P == 4305482709
Z = range(32)
L = [[min(5,3+pc(z&w)) for w in Z] for z in Z]
R = [[25-pc(z|w) for w in Z] for z in Z]
order = sorted(Z, key=lambda a:(pc(a),-a))
U = np.full((33,33),-1,dtype=np.int16)
U[1:,1:] = [[pc(a|b) for b in order] for a in order]
U = np.maximum.accumulate(np.maximum.accumulate(U,0),1)

# Exact joint rounding of the entire right menu to half ranks. Use bit 1
# as distinguished. In the remaining 25 bits sample one permutation:
# unmarked sets use its prefix chain; marked sets use its suffix chain.
# Only the positions of bits 2,3 affect any of the three-bit menu cuts.
menu = {}
for k in range(27):
    for h in range(9):
        c = tuple(max(-1,min(23,k-1-pc(t)+int(t>=8-h))) for t in range(8))
        y = sum(S(23,r) for r in c)
        assert y not in menu or menu[y]==c
        menu[y] = c
def union(c,e):
    return max((pc(t|u)+min(23,c[t]+e[u])
                for t in range(8) for u in range(8) if c[t]>=0 and e[u]>=0),default=-1)
# A nonempty self-compatible segment has top rank <=13. Filling rank 7
# everywhere is safe because every cross bound is at least 20.
assert all(max((pc(t)+r for t,r in enumerate(c) if r>=0),default=-1)<=13
           for c in menu.values() if union(c,c)<=25)
ys = sorted(y for y,c in menu.items() if y>=S(26,7) and union(c,c)<=25)
caps = [menu[y] for y in ys]
V = np.array([[union(c,e) for e in caps] for c in caps])
def half(j):
    return S(25,j//2)+S(25,(j-1)//2)
halfsize = np.array([half(j) for j in range(27)],dtype=np.int64)
rounded = []
for p2,p3 in permutations(range(1,26),2):
    pref = [2*int(p2<=r)+int(p3<=r) for r in range(14)]
    suff = [2*int(p2>25-r)+int(p3>25-r) for r in range(14)]
    js = []
    for c in caps:
        u = max(r for r,t in enumerate(pref) if r-pc(t)<=c[t])
        v = max(r for r,t in enumerate(suff) if r-pc(t)<=c[t|4])
        assert v <= u <= v+1
        js.append(u+v+1)
    rounded.append(js)
rounded = np.array(rounded)
assert np.all(halfsize[rounded].sum(axis=0)==600*np.array(ys,dtype=np.int64))
assert all(np.all(j[:,None]+j <= 2*V) for j in rounded)
assert all(half(j) in ys for j in range(14,26))
print("right rounding verified: menu, central sizes, simultaneous roundings:",
      len(menu),len(ys),len(rounded),flush=True)

# Left closure: inclusion on shared bits, left shifts on shared bits, moving
# a shared one to an omitted private bit, and private initial segments.
idx = {a:i for i,a in enumerate(order)}
@lru_cache(None)
def close(z,j):
    out = 1 << (32*z+j)
    if j:
        out |= close(z,j-1)
    for i in range(5):
        if not (z>>i)&1:
            out |= close(z|1<<i,j)
        else:
            for b in bits(order[j]):
                out |= close(z^(1<<i),idx[order[j]^(1<<b)])
            for h in range(i):
                if not (z>>h)&1:
                    out |= close(z^(1<<i)^(1<<h),j)
    return out
pre = [(1<<i)-1 for i in range(33)]
C = np.array([(U<=b).sum(axis=1)-1 for b in range(6)])
cl = [close(z,j) for z in Z for j in Z]
rawbad = [sum((pre[32]^pre[int(C[L[z][w],j+1])])<<(32*w) for w in Z)
          for z in Z for j in Z]
def maskor(iterable):
    v = 0
    for b in iterable: v |= b
    return v
conf = [maskor(rawbad[j] for j in bits(c)) for c in cl]
ok = [i for i in range(1024) if not cl[i]&conf[i]]
twins = {}
for i in ok:
    bad = sum(1<<j for j in ok if cl[j]&conf[i])
    twins.setdefault(bad,[]).append(i)
groups = list(twins.values())
E = [sum(1<<i for i,g in enumerate(groups) if bad>>g[0]&1) for bad in twins]
vs = [sum(1<<i for i in g) for g in groups]
wt = list(map(pc,vs))
allv = (1<<len(E))-1
adj = [allv^(e|1<<i) for i,e in enumerate(E)]
free = sum(1<<i for i,e in enumerate(E) if not e)
threshold = (32*P+I(31,6)-1)//I(31,6)
xs = []
def visit(cand,excluded,m,total):
    if not cand:
        if not excluded and total>=threshold:
            row = [pc((m>>(32*z))&pre[32]) for z in Z]
            assert all((m>>(32*z))&pre[32]==pre[row[z]] for z in Z)
            xs.append(row)
        return
    ub = total+sum(wt[i] for i in bits(cand))
    r = cand
    while r and ub>=threshold:
        b = r&-r
        i = b.bit_length()-1
        r ^= b
        n = E[i]&r
        mx = wt[i]
        while n:
            b = n&-n
            j = b.bit_length()-1
            r ^= b
            ub -= min(mx,wt[j])
            mx = max(mx,wt[j])
            n &= E[j]
    if ub<threshold: return
    pivot = min(bits(cand|excluded),key=lambda i:pc(cand&~adj[i]))
    for i in bits(cand&~adj[pivot]):
        b = 1<<i
        visit(cand&adj[i],excluded&adj[i],m|vs[i],total+wt[i])
        cand ^= b
        excluded |= b
m = maskor(vs[i] for i in bits(free))
visit(allv^free,0,m,pc(m))
X = np.array(xs,dtype=np.int64)
assert len(set(map(tuple,xs)))==len(xs)
assert all(np.all(U[x[:,None],x]<=L) for x in X)

# For half-rank indices j, feasibility is j_z+j_w <= 2R[z,w].
# At a maximal vector every trace has a tight partner (including self).
# Setting a_z=25-|z|-j_z gives a_z=max_w(dist(z,w)-a_w), equivalent
# on the cube to 1-Lipschitzness and a_z+a_(31^z)=5.
low = sorted((z for z in Z if pc(z)<=2),key=lambda z:(pc(z),z))
children = {z:[z^(1<<i) for i in bits(z)] for z in low}
earlier = {z:[z^(1<<i)^(1<<h) for i in bits(z) for h in range(i) if not z>>h&1] for z in low}
cross = {z:[w for w in low if w<z and pc(z)==pc(w)==2 and not z&w] for z in low}
a = [-1]*32
right = []
nright = 0
def enumerate_right(n):
    global nright
    if n==len(low):
        nright += 1
        j = [25-pc(z)-a[z] for z in Z]
        if I(10,2)*sum(halfsize[j])>=32*P:
            right.append(j)
        return
    z = low[n]
    lo,hi = 0,5
    for w in children[z]:
        lo,hi = max(lo,a[w]-1),min(hi,a[w]+1)
    for w in earlier[z]:
        lo = max(lo,a[w])
    for w in cross[z]:
        lo,hi = max(lo,4-a[w]),min(hi,6-a[w])
    for v in range(lo,hi+1):
        a[z],a[z^31] = v,5-v
        enumerate_right(n+1)
enumerate_right(0)
J = np.array(right,dtype=np.int64)
Y = halfsize[J]
assert all(np.all(j[:,None]+j<=2*np.array(R)) for j in J)
scores = X @ Y.T
v = int(scores.max())
i,j = map(int,np.unravel_index(scores.argmax(),scores.shape))
print("left threshold, left profiles, maximal right profiles, right profiles after filter:",
      threshold,len(X),nright,len(Y))
print("pairs evaluated, maximum, number > P, number = P, largest below P:",
      scores.size,v,int((scores>P).sum()),int((scores==P).sum()),int(scores[scores<P].max()))

# For each 8-block in the 10 left/shared coordinates, compute the largest
# permissible x_z if *every* member must meet the block at least five times.
# An 8-block involving right coordinates can be enlarged on the left/shared
# side instead, since each occupied rectangle contains the empty right set.
contained = np.zeros(len(X),dtype=bool)
for block in combinations(range(10),8):
    b = sum(1<<t for t in block)
    allowed = [next((k for k,o in enumerate(order)
                     if pc(((31^o)|(z<<5))&b)<5),32) for z in Z]
    contained |= np.all(X<=allowed,axis=1)
if np.any(~contained):
    other = int(scores[~contained].max())
    print("left profiles breaking every 8-block cap; best qualified pairing; deficit:",
          int((~contained).sum()),other,P-other)

x,y,r = X[i].tolist(),Y[j].tolist(),J[j].tolist()
occ = [z for z in Z if x[z]*y[z]]
mi,mz = (37,None),(37,None)
for z in occ:
    for w in occ:
        if w>z: continue
        ul = max(pc(b|c) for b in order[:x[z]] for c in order[:x[w]])
        ur = max((b|c)+min(25,(r[z]-b)//2+(r[w]-c)//2) for b in (0,1) for c in (0,1))
        mi = min(mi,(5+pc(z&w)-ul,(z,w)))
        mz = min(mz,(31-pc(z|w)-ur,(z,w)))
assert min(mi[0]-2,mz[0]-6)>=0 and sum(b*c for b,c in zip(x,y))==v
print("winner direct minimum intersection and common omissions (witness masks):",mi,mz)
print("winner (x,y) in trace mask order 0..31:",list(zip(x,y)))
```
