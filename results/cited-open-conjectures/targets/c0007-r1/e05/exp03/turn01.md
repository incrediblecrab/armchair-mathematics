```python
from itertools import combinations as C
from collections import Counter, defaultdict

seed = 0xaf575f7bfbbf3abff9abfff73ff852ff56fe9bafa0
V = range(19)
A = [0] * 19
for i, (a, b) in enumerate(C(V, 2)):
    if seed >> i & 1:
        A[a] |= 1 << b
        A[b] |= 1 << a

def red(a, b):
    return (A[a] >> b) & 1

def path_count(vertices, edge):
    return sum(not (edge(a,e) or edge(b,e) or edge(b,d) or edge(c,d))
               for a,b,c,d,e in C(vertices, 5))

def clique_count(vertices, k, edge):
    return sum(all(edge(a,b) for a,b in C(q,2)) for q in C(vertices,k))

print("seed: red K5, blue AP5 =", clique_count(V,5,red), path_count(V,red))
assert not path_count(V,red) and not clique_count(V,5,red)

omega = bytearray(1 << 19)
for m in range(1,1 << 19):
    bit = m & -m
    rest = m ^ bit
    omega[m] = max(omega[rest], 1 + omega[rest & A[bit.bit_length()-1]])

sizes = [t.bit_count() for t in range(16)]
def catalogue(n, left):
    counts, reps, private = Counter(), {}, Counter()
    for q in C(V,n):
        S, P = (q[-4:], q[:-4]) if left else (q[:4], q[4:])
        p = sum(1 << x for x in P)
        private[omega[p]] += 1
        mask = sum(red(a,b) << i for i,(a,b) in enumerate(C(S,2)))
        h, common, sep = [omega[p]], [p], [0]
        for t in range(1,16):
            bit = t & -t
            prev = t ^ bit
            v = S[bit.bit_length()-1]
            common.append(common[prev] & A[v])
            sep.append(sep[prev] | (1 << v))
            ok = h[prev] >= 0 and not (sep[prev] & ~A[v])
            h.append(omega[common[t]] if ok else -1)
        key = (mask, tuple(h))
        counts[key] += 1
        reps.setdefault(key,q)
    return counts, reps, private

L, lex, lh = catalogue(13,True)
R, rex, rh = catalogue(16,False)
print("left: tiles, profiles, private omega histogram",sum(L.values()),len(L),dict(lh))
print("right: tiles, profiles, private omega histogram",sum(R.values()),len(R),dict(rh))
by_mask = defaultdict(list)
for key in R:
    by_mask[key[0]].append(key)

hist, eligible = Counter(), Counter()
best, bestpair = 99, None
for lk, lc in L.items():
    mask, a = lk
    for rk in by_mask[mask]:
        b = rk[1]
        score = max(sizes[t]+a[t]+b[t] for t in range(16) if a[t]>=0)
        mult = lc * R[rk]
        hist[score] += mult
        if a[0]==2 and b[0]==3:
            eligible[score] += mult
        if score < best:
            best, bestpair = score, (lk,rk)
print("all equal-mask tile pairs by glued red omega",dict(sorted(hist.items())))
print("pairs with private omega (2,3) by glued red omega",dict(sorted(eligible.items())))

if bestpair:
    lk,rk = bestpair
    u,v = lex[lk],rex[rk]
    def glued(i,j):
        if j<13:
            return red(u[i],u[j])
        if i>=9:
            return red(v[i-9],v[j-9])
        return 1
    N=range(25)
    mask25=sum(glued(i,j)<<p for p,(i,j) in enumerate(C(N,2)))
    print("best example: omega; left/right seed vertices (1-based); mask",
          best,tuple(i+1 for i in u),tuple(i+1 for i in v),hex(mask25))
    print("direct counts: red K6 / 177100, blue AP5 / 53130",
          clique_count(N,6,glued),path_count(N,glued))

front = []
for m in sorted({k[0] for k in L}):
    group = [k for k in L if k[0]==m and k[1][0]==2]
    for k in group:
        if not any(j!=k and all(x<=y for x,y in zip(j[1],k[1])) for j in group):
            front.append(k)
print("undominated eligible left profiles",len(front))
for m,h in front[:80]:
    print("left",m,h,"seed vertices",tuple(i+1 for i in lex[m,h]))
```
