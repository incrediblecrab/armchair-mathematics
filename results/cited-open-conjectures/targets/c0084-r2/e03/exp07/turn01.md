```python
import numpy as np
from collections import Counter, defaultdict, deque

I = np.eye(8, dtype=np.int64)
G = 2*I.copy()
for i,j in [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(2,7)]:
    G[i,j] = G[j,i] = -1
S = np.array([I - np.outer(G[:,i], I[i]) for i in range(8)])
P = (0,1,2,3,4,5,7)
one = np.ones(8, dtype=np.int64)
from sympy import Matrix
ir = np.array(Matrix(G).inv()*Matrix(one), dtype=np.int64).ravel()
assert np.array_equal(G@ir, one)

roots = set(map(tuple,I))
queue = deque(roots)
while queue:
    v = np.array(queue.popleft())
    for i,k in enumerate(G@v):
        if k < 0:
            w = v.copy()
            w[i] -= k
            key = tuple(w)
            if key not in roots:
                roots.add(key)
                queue.append(key)
assert len(roots) == 120
R = np.array(sorted(roots, key=lambda x:(sum(x),x)))
T = np.concatenate(([I], I[None,:,:] - (R@G)[:,:,None]*R[:,None,:]))
cidx = 1+next(i for i,r in enumerate(R) if np.array_equal(r,I[2]))

def maximal_for(root):
    # Omega*m is the minimal representative sending theta to -root.
    v = -G@root
    m = I.copy()
    while np.any(v < 0):
        i = int(np.flatnonzero(v < 0)[0])
        v = S[i]@v
        m = m@S[i]
    assert np.array_equal(v, I[6])
    return -m

sigma = I[1]+I[2]+I[3]+I[7]
A,C,B = map(maximal_for, (sigma+I[2], sigma, -sigma))
def length(m):
    return int(np.count_nonzero(R@(m@one) < 0))
assert [length(m) for m in (A,C,B)] == [87,88,95]
assert np.array_equal(T[cidx]@A, C)

elems, words, index = [], [], {}
def register(m,w):
    key = m.tobytes()
    if key not in index:
        index[key] = len(elems)
        elems.append(m)
        words.append(w)
    return index[key]

e = register(I, ())
short = [e]
layer = [e]
for k in range(1,5):
    following = []
    for n in layer:
        for i in P:
            m = elems[n]@S[i]
            if m.tobytes() not in index:
                following.append(register(m, words[n]+(i,)))
    short.extend(following)
    layer = following
small = [n for n in short if len(words[n]) <= 2]

fine = [e]
seen = {tuple(I[:,5])}
for n in fine:
    for i in P:
        if elems[n][i,5] > 0:
            m = S[i]@elems[n]
            key = tuple(m[:,5])
            if key not in seen:
                seen.add(key)
                fine.append(register(m,(i,)+words[n]))
assert len(fine) == 56
assert all(length(elems[n]) == len(words[n]) for n in set(fine+short))

pairs = defaultdict(list)
pairs[e,e].append("calibration")
for h in short[1:]:
    for g in (e,h):
        pairs[g,h].append("g=e,h")
    for g in small:
        pairs[g,h].append("len(g)<=2")
for h in fine[1:]:
    for g in fine:
        pairs[g,h].append("finer")
print("proper short tops by cut length",sorted(Counter(len(words[h]) for h in short[1:]).items()),
      "short starts",len(small),"finer proper tops",len(fine)-1,"distinct pairs",len(pairs)-1,flush=True)

bits8 = 1 << np.arange(8)
shift = np.arange(8,dtype=np.int64)*4
power = 1 << shift
direction = G@power
def pack(v):
    return (v+8)@power
def unpack(k):
    return ((k>>shift)&15)-8

starts, tops = {}, {}
for g in {g for g,h in pairs}:
    a = A@elems[g]
    y = T@a
    left = y@one
    right = (ir@y)@G
    starts[g] = (pack(a.T), (left<0)@bits8, (right<0)@bits8, (left@R.T<0).sum(axis=1))
for h in {h for g,h in pairs}:
    u = B@elems[h]
    dl = int((u@one<0)@bits8)
    dr = int(((ir@u)@G<0)@bits8)
    tops[h] = (pack(u.T),dl,dr,length(u),tuple(i for i in range(8) if not dr & (1<<i)))

# For a top maximal on its right descents, Bruhat comparison needs only
# its projections onto maximal parabolics omitting a right ascent.
needed = [defaultdict(set) for i in range(8)]
for g,h in pairs:
    for i in tops[h][4]:
        needed[i][tops[h][0][i]].add(starts[g][0][i])

tables = [{} for _ in range(8)]
rootsteps = np.concatenate(([0],(R@G)@power))
def build_table(i):
    if not needed[i]:
        return
    origin = int(pack(I[i]))
    level = np.array([origin],dtype=np.int64)
    levels = []
    while len(level):
        levels.append(level)
        children = []
        for j in range(8):
            k = ((level>>shift[j])&15)-8
            sel = k>0
            children.append(level[sel] - k[sel]*direction[j])
        level = np.unique(np.concatenate(children))
    orbit = np.sort(np.concatenate(levels))
    assert np.all(orbit[1:] != orbit[:-1])
    perm = [np.searchsorted(orbit,orbit-(((orbit>>shift[j])&15)-8)*direction[j]) for j in range(8)]

    # For each start projection, index every t' t a projection, including
    # identity in either slot. No quotient edge is used as an actual edge.
    endpoints = {}
    for ak in set().union(*needed[i].values()):
        y = T@unpack(ak)
        p = pack(y)[:,None] - np.column_stack((np.zeros(len(y),dtype=np.int64),y@R.T))*rootsteps
        idx = np.searchsorted(orbit,p)
        assert np.array_equal(orbit[idx],p)
        endpoints[ak] = idx

    children = defaultdict(list)
    visited = {origin}
    for bk in needed[i]:
        k = bk
        while k not in visited:
            visited.add(k)
            v = unpack(k)
            j = int(np.flatnonzero(v<0)[0])
            parent = k-v[j]*direction[j]
            children[parent].append((k,j))
            k = parent
    def visit(k,ideal):
        for ak in needed[i].get(k,()):
            tables[i][ak,k] = np.packbits(ideal[endpoints[ak]],axis=1,bitorder="little")
        for child,j in children.get(k,()):
            visit(child,ideal | ideal[perm[j]])
    ideal = np.zeros(len(orbit),dtype=bool)
    ideal[np.searchsorted(orbit,origin)] = True
    visit(origin,ideal)
    print("projection",i+1,"orbit",len(orbit),"distinct bounds",len(needed[i]),flush=True)

for i in range(8):
    build_table(i)

def digits(n):
    return ''.join(str(i+1) for i in words[n]) or 'e'
def gens(mask):
    return ''.join(str(i+1) for i in range(8) if int(mask)&(1<<i)) or '-'

stats = defaultdict(Counter)
hist = defaultdict(Counter)
failed = []
example = None
example_score = None
for (g,h),tags in pairs.items():
    ak,dl,dr,ly = starts[g]
    bk,ul,ur,L,axes = tops[h]
    mats = [tables[i][ak[i],bk[i]] for i in axes]
    packed = mats[0].copy()
    for mat in mats[1:]:
        packed &= mat
    ok = np.unpackbits(packed,axis=1,count=121,bitorder='little')
    assert np.array_equal(ok[:,0],ok[0])
    if not ok[0,0]:
        continue
    deg = ok[:,1:].sum(axis=1).astype(int)
    assert np.all(deg[ok[:,0].astype(bool)]>=L)
    up = ok[0].astype(bool) & (ly>ly[0])
    pos = up & (deg>L)
    kr,kl = int(dr[0])&ur,int(dl[0])&ul
    elig_r,elig_l = (dr&kr)==kr,(dl&kl)==kl
    nr,nl = int((pos&elig_r).sum()),int((pos&elig_l).sum())
    if (g,h)==(e,e):
        assert (deg[0],deg[cidx],(up&elig_r).sum()) == (95,96,1)
    if (g,h)!=(e,e):
        tags = tags+["union"]
    for tag in tags:
        st = stats[tag]
        st['comparable'] += 1
        if deg[0] == L:
            st['zero'] += 1
            if pos.any():
                st['zero_with_rise'] += 1
                st['Cg_witness'] += int(pos[cidx])
                st['direct_misses'] += int(nr==0)
                st['inverse_misses'] += int(nl==0)
                hist[tag,'direct'][nr] += 1
                hist[tag,'inverse'][nl] += 1
    if deg[0]==L and pos.any() and (g,h)!=(e,e):
        score = (min(nr,nl), nr+nl, -int(not pos[cidx]), int(up.sum()), len(words[h])+len(words[g]))
        if nr==0 or nl==0 or example_score is None or score<example_score:
            row = (digits(g),digits(h),int(ly[0]),L,int(deg[0]),gens(kr),gens(kl),
                   [(''.join(map(str,R[t-1])),int(ly[t]),int(deg[t]),gens(dr[t]),gens(dl[t]))
                    for t in np.flatnonzero(up)])
            if nr==0 or nl==0:
                failed.append(row)
            if example_score is None or score<example_score:
                example_score,example = score,row
for tag in ('calibration','g=e,h','len(g)<=2','finer','union'):
    print(tag,dict(stats[tag]),"direct detector multiplicities",dict(sorted(hist[tag,'direct'].items())),
          "inverse",dict(sorted(hist[tag,'inverse'].items())))
print("failure count",len(failed),"first failures",failed[:3])
print("example (g,h,length a,length u,degree a,K-right,K-left; upward root,length,degree,DR,DL)",example)
```
