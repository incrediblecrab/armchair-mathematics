```python
from collections import Counter
from itertools import combinations

J = (0, 1, 3, 4)
LIMIT = 16
# A label (i,j,b,k) denotes the wall (v,e_i+b*e_j)=k; indices here are zero-based.
S = ((0,1,1,1), (0,1,-1,0), (1,2,-1,0), (2,3,-1,0), (2,3,1,0))
roots = [(i,j,b) for i,j in combinations(range(4),2) for b in (-1,1)]

def reflect(v, lab, scale):
    i,j,b,k = lab
    u = list(v)
    u[i], u[j] = scale*k-b*v[j], b*(scale*k-v[i])
    return tuple(u)

def bits(m):
    while m:
        a = m & -m
        yield a.bit_length()-1
        m ^= a

# Track the orbit of p at scale 2 and the actual maximal lift's alcove
# at scale 6. The regular base-alcove point rho/6 has trivial stabilizer.
p = (1,1,0,0)
base = (3,2,1,0)
maxbase = base
for j in J:
    maxbase = reflect(maxbase,S[j],6)
V, C, word, parent, gen = [p], [maxbase], [""], [-1], [-1]
idx = {p:0}
for x,v in enumerate(V):
    if len(word[x]) == LIMIT:
        continue
    for j,s in enumerate(S):
        u = reflect(v,s,2)
        if u not in idx:
            idx[u] = len(V)
            V.append(u)
            C.append(reflect(C[x],s,6))
            word.append(str(j)+word[x])
            parent.append(x)
            gen.append(j)

n = len(V)
bit = [1<<i for i in range(n)]
length = list(map(len,word))
rank = [0]*(LIMIT+1)
cls = [sum((a%2)<<i for i,a in enumerate(v)) for v in V]
classes = [0]*16
for x in range(n):
    rank[length[x]] |= bit[x]
    classes[cls[x]] |= bit[x]
assert all(a.bit_count()==2 for a in cls) and len(set(C))==n

# Project every subword. Appending w_J at the right does not change the
# projected interval, and below a maximal top each included coset is full.
down = [1]
up = [0]*n
for t in range(n):
    if t:
        m = down[parent[t]]
        s = S[gen[t]]
        m2 = m
        for a in bits(m):
            m2 |= bit[idx[reflect(V[a],s,2)]]
        down.append(m2)
    for x in bits(down[t]):
        up[x] |= bit[t]

# Count symmetry orbits too, but scan EVERY top in the given coordinates
# so the coordinate-dependent complementary-pair filter cannot miss a witness.
rep = list(range(n))
def find(t):
    while rep[t]!=t:
        rep[t] = rep[rep[t]]
        t = rep[t]
    return t
for a,b in zip(J,J[1:]):
    perm = list(range(5))
    perm[a],perm[b] = b,a
    image = [0]
    for t in range(1,n):
        z = idx[reflect(V[image[parent[t]]],S[perm[gen[t]]],2)]
        image.append(z)
        rep[find(t)] = find(z)

lo = list(map(min, zip(*V)))
hi = list(map(max, zip(*V)))
nbr, higher, maximal = [0]*n, [0]*n, [0]*n
for x,v in enumerate(V):
    fixed = 0
    for i,j,b in roots:
        # The target's doubled i-coordinate is 2*k-b*v[j].
        for k in range((lo[i]+b*v[j]+1)//2, (hi[i]+b*v[j])//2+1):
            lab = (i,j,b,k)
            u = reflect(v,lab,2)
            if u==v:
                fixed += 1
                continue
            y = idx.get(u)
            if y is None:
                continue
            assert not (nbr[x]&bit[y])
            nbr[x] |= bit[y]
            if length[y]>length[x]:
                assert up[x]&bit[y]
                higher[x] |= bit[y]
                if reflect(C[x],lab,6)==C[y]:
                    maximal[x] |= bit[y]
            else:
                assert length[y]<length[x] and down[x]&bit[y]
    assert fixed==4 and (nbr[x]&down[x]).bit_count()==length[x]

stats, hist, bylen = Counter(), Counter(), Counter()
eligible_tops = set()
best = {}
for t,P in enumerate(down):
    L = length[t]+4
    positive = 0
    degree = {}
    for x in bits(P):
        d = 4+(nbr[x]&P).bit_count()
        assert d>=L
        degree[x] = d
        if d>L:
            positive |= bit[x]
    stats["comparable"] += P.bit_count()
    stats["zero"] += (P^positive).bit_count()
    for x in bits(P^positive):
        witnesses = up[x]&positive
        if not witnesses:
            continue
        eligible_tops.add(t)
        stats["eligible"] += 1
        bylen[length[t]] += 1
        comp = witnesses&classes[15^cls[x]]
        r = length[x]
        gap2 = comp & (rank[r+2] if r+2<=LIMIT else 0)
        det = maximal[x]&positive
        cover = det&rank[r+1]
        dc,cc = det.bit_count(),cover.bit_count()
        hist[cc,dc-cc] += 1
        stats["complement"] += bool(comp)
        stats["complement_gap2"] += bool(gap2)
        stats["no_detecting_cover"] += not cover
        stats["complement_no_detecting_cover"] += bool(comp) and not cover
        stats["gap2_no_detecting_cover"] += bool(gap2) and not cover
        stats["counterexamples"] += not det
        qpos = higher[x]&positive
        z = next(bits(gap2 or comp or witnesses))
        for kind,ok in (("closest",True),("no_cover",not cover),("counterexample",not det)):
            if not ok:
                continue
            score = (not bool(gap2),not bool(comp),dc,cc,-(qpos.bit_count()-dc),
                     length[t],length[x],t,x)
            if kind not in best or score<best[kind][0]:
                best[kind]=(score,t,x,z)

def getlabel(x,y):
    v,u = V[x],V[y]
    for i,j,b in roots:
        a = u[i]+b*v[j]
        if a%2==0:
            lab = (i,j,b,a//2)
            if reflect(v,lab,2)==u:
                return (i+1,j+1,b,a//2)
    raise AssertionError((x,y))

print("tops, arm orbits, tops per minimal length:",n,len({find(t) for t in range(n)}),
      [r.bit_count() for r in rank])
print("counts (all labeled tops):",dict(stats))
print("eligible tops, eligible top orbits:",len(eligible_tops),len({find(t) for t in eligible_tops}))
print("eligible pairs by minimal top length:",sorted(bylen.items()))
print("histogram (#positive actual maximal covers, #positive actual maximal noncovers):",sorted(hist.items()))
for kind,(_,t,x,z) in best.items():
    P = down[t]
    D = lambda a: 4+(nbr[a]&P).bit_count()
    def row(a):
        return (word[a]+"0134",length[a]+4,V[a],D(a))
    print(kind,"(word in product order, length, doubled vertex, full degree)")
    print("w,x,z:",row(t),row(x),row(z))
    print("witness comparable, complementary:",bool(down[z]&bit[x]),cls[z]^cls[x]==15)
    print("ALL upward actual maximal endpoints (one-based i,j,b,k; endpoint):",
          [(getlabel(x,y),row(y)) for y in bits(maximal[x]&P)])
    print("positive upward quotient images not actual maximal endpoints:",
          [(getlabel(x,y),row(y)) for y in bits(higher[x]&P&~maximal[x]) if D(y)>length[t]+4])
```
