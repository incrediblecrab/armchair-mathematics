```python
from collections import Counter, defaultdict, deque
from functools import cache
from itertools import combinations
import base64, zlib

D = [(a,b) for a,b in combinations(range(10),2) if 1 < b-a < 9]
bit = {e:1<<i for i,e in enumerate(D)}
def edge(a,b):
    return bit.get(tuple(sorted((a,b))),0)

@cache
def tri(a,b):
    if b-a<=1:
        return (0,)
    return tuple(x|y|edge(a,k)|edge(k,b) for k in range(a+1,b)
                 for x in tri(a,k) for y in tri(k,b))

T = sorted(tri(0,9))
F = [sum(edge(a,b) for b in range(10)) for a in range(10)]
N = sorted(set(T)-set(F))
assert len(T)==len(set(T))==1430 and len(N)==1420 and all(t.bit_count()==7 for t in T)
ears = [edge((i-1)%10,(i+1)%10) for i in range(10)]
assert all(sum(bool(t&e) for t in T)==429 for e in ears)
G = [(s,r) for s in (-1,1) for r in range(10)]
@cache
def image(t,s,r):
    return sum(edge((s*a+r)%10,(s*b+r)%10) for a,b in D if t&bit[a,b])

# Independent replay of the retained absence certificate, with no LP solver.
encoded = ("eNotz00rRGEUB/Ae5znPM/eii2J5NwwThkJSNuwslL0vQfkGUyONGRs1M5QQZZqhUV4WTFEW8loz8tIQo5m8JBtsCPlfrH73/DvnOedSu01FE/xpgB2OA8rykmERnfO6Q5RTCF1L+vuPpGFLo3mZC9BsW+NLWNyRZr9py5LOeX2BttIFvYlZq0AJ/UuMLVnWc8hjpuMxD8Py3hV9asAR2lM5BBV9EUybVBmXSQb76sNlyap+p92m6nfy482aJL8ZXqCngTuucwjdi/oAa2szfA3qtjhkWuRJ6B1UnhjvosUzpwN4pf6d8ljVMC6m1BmWN0b+P7yT4kk553lf6V7duGzZtCrvVBoXtITpQl3h91oDcltnkbSHKeUk1LXFWezojnIeDDzKKBg80bdgyMdBtATEF++jHBUBtQeD4gjHWhQSQeUcPS0e5DXqGZFRs6g3xAv7MJcSPvVs/ABfpW0v")
raw = iter(zlib.decompress(base64.b64decode(encoded)))
def get():
    x = s = 0
    while True:
        b = next(raw)
        x |= (b&127)<<s
        if b<128:
            return x
        s += 7

den, num = get(), get()
entries = [(get(),tuple(get() for _ in range(get()))) for _ in range(num)]
assert next(raw,None) is None and (den,num)==(3,54)
omitted = {image(0xfe,*g) for g in G}
def check_cover(entries,survivors):
    counts = Counter()
    for w,ids in entries:
        C = [T[i] for i in ids]
        assert w>0 and all(not t&u for t,u in combinations(C,2))
        for g in G:
            for t in C:
                counts[image(t,*g)] += w
    assert set(counts)==survivors and set(counts.values())=={20*den}
    return sum(w for w,_ in entries)

assert check_cover(entries,set(N)-omitted)==1280
# Three consecutive rotations of 0xfe are pairwise disjoint. Their dihedral
# average fills precisely the missing orbit, giving a short full-cover extension.
extra = tuple(T.index(image(0xfe,1,r)) for r in range(3))
assert check_cover(entries+[(20,extra)],set(N))==1300
print("Pure-integer cover replay: absent 1280/3; full 1300/3; extra triple IDs:",extra)
grouped = defaultdict(list)
for w,ids in entries:
    grouped[w].append(",".join(map(str,ids)))
for w in sorted(grouped):
    print(f"{w}:"," ".join(grouped[w]))

# No symmetry pruning for the dual check: count each labelled clique once.
def price(t):
    E = [i for i,e in enumerate(ears) if t&e]
    if len(E)==2:
        a,b = E
        return 2 if min(b-a,10+a-b)==3 else 1
    return 3 if len(E)==5 else 2
z = list(map(price,N))
adj = [sum(1<<j for j in range(i+1,len(N)) if not t&N[j]) for i,t in enumerate(N)]
hist, peak = Counter(), Counter()
def extend(q,k,val):
    while q:
        b = q&-q
        q ^= b
        i = b.bit_length()-1
        v = val+z[i]
        hist[k+1] += 1
        if v>peak[k+1]:
            peak[k+1] = v
        extend(q&adj[i],k+1,v)
extend((1<<len(N))-1,0,0)
assert max(peak.values())==6 and sum(z)==2600
print("All labelled nonfan cliques (size, count, peak numerator):",
      [(k,hist[k],peak[k]) for k in sorted(hist)],flush=True)

# Deterministic Hopcroft-Karp, with sorted mask inputs. This avoids dependence
# on any external library for verifying the two anchored integral partitions.
def match(L,R):
    A = [[j for j,v in enumerate(R) if not u&v] for u in L]
    m = len(L)
    p,q = [-1]*m,[m]*len(R)
    inf = m+2
    while True:
        d = [0 if j<0 else inf for j in p]+[inf]
        Q = deque(i for i in range(m) if d[i]==0)
        while Q:
            i = Q.popleft()
            if d[i]>=d[m]:
                continue
            for j in A[i]:
                u = q[j]
                if d[u]==inf:
                    d[u] = d[i]+1
                    if u!=m:
                        Q.append(u)
        if d[m]==inf:
            break
        def dfs(i):
            if i==m:
                return True
            for j in A[i]:
                u = q[j]
                if d[u]==d[i]+1 and dfs(u):
                    q[j] = i
                    p[i] = j
                    return True
            d[i] = inf
            return False
        for i in range(m):
            if p[i]<0:
                dfs(i)
    return [(i,j) for i,j in enumerate(p) if j>=0]

for anchor,a,b in [(F[0],0x1,0x40),(0xfe,0x80,0x40)]:
    S = [t for t in N if t&anchor]
    common = [t for t in S if a&t and b&t]
    L = [t for t in S if a&t and not b&t]
    R = [t for t in S if b&t and not a&t]
    X = [t for t in S if not (a|b)&t]
    p = match(L,R)
    assert len(L)==len(R)==len(p)
    bins = [[t] for t in common]+[[L[i],R[j]] for i,j in p]
    q = match(X,[sum(C) for C in bins])
    for i,j in q:
        bins[j].append(X[i])
    assert len(q)==len(X) and sorted(t for C in bins for t in C)==S
    assert all(not t&u for C in bins for t,u in combinations(C,2))
    print("Anchored partition",hex(anchor),"survivors",len(S),"common,L,R,X",
          tuple(map(len,(common,L,R,X))),"matched",len(p),len(q),
          "bin histogram",sorted(Counter(map(len,bins)).items()),flush=True)

def canonical(I):
    return min(tuple(sorted((s*i+b)%10 for i in I)) for s,b in G)
types = Counter(canonical(I) for I in combinations(range(10),3)
                if all(F[i]&F[j] for i,j in combinations(I,2)))
for I,m in sorted(types.items()):
    S = [t for t in T if all(t&F[i] for i in I)]
    used, pairs = set(), []
    for a in S:
        if a not in used:
            b = next((b for b in S if b not in used and not a&b),None)
            if b is not None:
                pairs.append((a,b))
                used.update((a,b))
    assert len(S)==497 and len(used)==2*len(pairs) and len(pairs)>=68
    assert all(not a&b for a,b in pairs)
    print("Triple",I,"multiplicity",m,"full greedy matching",len(pairs),
          "family bound",497-len(pairs))
```
