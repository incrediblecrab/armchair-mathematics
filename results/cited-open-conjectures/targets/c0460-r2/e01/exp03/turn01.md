```python
from collections import Counter, defaultdict, deque
from functools import cache
from math import isqrt

Q = 10**12

@cache
def weight(p):
    return isqrt(Q*Q // p)  # certified lower bound: weight(p)/Q <= 1/sqrt(p)

stats = defaultdict(Counter)
near = {}
miss = defaultdict(list)

def test(family, param, rim, closed, chords):
    gaps = list(zip(rim, rim[1:]))
    if closed:
        gaps.append((rim[-1], rim[0]))
    chords = sorted({tuple(sorted(e)) for e in chords})
    forced = set(chords)  # a parallel rim gap must have length >= 2
    m = 1 + max(max(rim), max((v for e in chords for v in e), default=-1))
    d = [0]*m
    for a,b in gaps + chords:
        d[a] += 1
        d[b] += 1
    assert min(d) > 0
    hist = Counter(d[a]*d[b] for a,b in chords)
    n = m
    for a,b in gaps:
        # S=n-2R=sum_edges (1/sqrt(d_a)-1/sqrt(d_b))^2.
        # Long minus unit contribution has sign (d_a-2)(d_b-2).
        # Lengths beyond 2 add only zero square differences.
        if (d[a]-2)*(d[b]-2) > 0 or tuple(sorted((a,b))) in forced:
            n += 1
            hist[2*d[a]] += 1
            hist[2*d[b]] += 1
        else:
            hist[d[a]*d[b]] += 1
    su = n*Q - 2*sum(c*weight(p) for p,c in hist.items())
    st = stats[family]
    st["parameter_cases"] += 1
    st["max_S_upper_scaled"] = max(st["max_S_upper_scaled"], su)
    if su <= 2*Q:
        st["S<=2"] += 1
        return

    # A k-leaf spanning tree certifies 2 rad <= n-k+2.
    # This leaf count persists under ANY subdivision: extend a cut
    # non-tree edge as a pendant path, replacing a leaf at worst.
    parent = list(range(m))
    td = [0]*m
    def root(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    for a,b in chords + gaps:
        u,v = root(a),root(b)
        if u != v:
            parent[u] = v
            td[a] += 1
            td[b] += 1
    assert sum(td) == 2*(m-1)
    k = td.count(1)
    if su > k*Q:
        adj = [[] for _ in d]
        for a,b in chords + gaps:
            adj[a].append(b)
            adj[b].append(a)
        for start in dict.fromkeys([d.index(max(d)),0,m//3,2*m//3,m-1]):
            seen = {start}
            q = deque([start])
            deg = [0]*m
            while q:
                a = q.popleft()
                for b in adj[a]:
                    if b not in seen:
                        seen.add(b)
                        q.append(b)
                        deg[a] += 1
                        deg[b] += 1
            k = max(k,deg.count(1))
            if su <= k*Q:
                break
    if su <= k*Q:
        st["leaf_rejected"] += 1
    else:
        st["unresolved"] += 1
        if len(miss[family]) < 4:
            miss[family].append(param)
    key = k*Q-su
    if family not in near or key < near[family][0]:
        near[family] = (key,param,k,n,dict(sorted(hist.items())))

for T in (4,6,8,12,16,24,32,48,64,96,128):
    tips = list(range(T))
    for block in sorted({1,2,3,max(1,T//4),T//2}):
        for phase in sorted({0,block//2}):
            chords = [(i,T+((i+phase)//block)%2) for i in tips]
            for closed in (False,True):
                family = "two-hub cycle" if closed else "two-hub path"
                test(family,(T,block,phase,"outside"),tips,closed,chords)
                for cut in sorted({0,T//4,T//2,T}):
                    rim = [T]+tips[:cut]+[T+1]+tips[cut:]
                    test(family,(T,block,phase,"on rim",cut),rim,closed,chords)

for h in (3,4,5,8,12):
    for f in (2,3,4,6,8,12,16,24):
        T = h*f
        for block in sorted({1,2,max(1,f//2),f}):
            for overlap in (0,4,1):
                rim, chords = [], []
                for i in range(h):
                    rim.append(T+i)
                    for j in range(f):
                        v = i*f+j
                        rim.append(v)
                        a = (i+j//block)%h
                        chords.append((v,T+a))
                        if overlap and j%overlap == 0:
                            chords.append((v,T+(a+1)%h))
                test("staggered rim",(h,f,block,overlap),rim,True,chords)

def gray_chords(dim):
    N = 1<<dim
    # Gray word at rim position i is i^(i>>1). Flipping its bit b
    # toggles precisely the lowest b+1 bits of the inverse position.
    return [(i,j,b,min(j-i,N-j+i))
            for i in range(N) for b in range(dim)
            if (j := i^((1<<(b+1))-1)) > i and min(j-i,N-j+i)>1]

for dim in (3,4):
    edges = gray_chords(dim)
    rim = list(range(1<<dim))
    for mask in range(1<<len(edges)):
        test("Gray exhaustive",(dim,mask),rim,True,
             [(i,j) for t,(i,j,b,s) in enumerate(edges) if mask>>t&1])

for dim in range(5,11):
    N = 1<<dim
    edges = gray_chords(dim)
    for span in sorted({min(w,N//2) for w in (3,5,9,17,33,65,N//2)}):
        for mode in range(6):
            def keep(i,j,b):
                return (True,i%2==0,i%4==0,min(i%8,j%8)==0,
                        b%2==0,(i//8+b)%3==0)[mode]
            test("Gray bounded",(dim,span,mode),list(range(N)),True,
                 [(i,j) for i,j,b,s in edges if s<=span and keep(i,j,b)])

print("Scale:", Q, "; each rejection covers every legal integer gap vector.")
for family,st in stats.items():
    print(family, dict(st))
    if family in near:
        print("  tightest leaf bound (scaled k-S lower bound, parameters, k,",
              "order at maximum S, degree-product histogram):",near[family])
    if miss[family]:
        print("  unresolved parameters:",miss[family])
```
