```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter, defaultdict
import base64, zlib, time

data = "c-rllzY&8V6o)A&QdndJN5}|_kdY`XEHVUz1!GW9q{tW!K$(IfXz+5rJLN8#)8Oy3fOlB%_>_N)0RX`F6r7J@PTEhbz##1r$?Yos6MhT$2LOOQVZuuN$SNTrMzNsFU6=BqvC+4z`=Yja`A_%_?UH;EGIQZ-lr8ZcVvlJM0I=-*k1-$z-uV&P{z4?q`yBKCZ+?i>g~)Bw{^{snWBuPP=M~<V-Q7wj>k9t=m9o5~cmI`|Y*NZKzRAkJ5r_K<<_^4qId<(`>*!p!(YFd^>pyX}kQtDk|LuL-?k&83F{PPKH{|B*v#Sl3TmP<g<?y@!c)?Ry"

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

masks = list(bits(int.from_bytes(zlib.decompress(base64.b85decode(data)), "little")))
assert len(masks) == 396
k = 7

def world(m, fixed):
    # On a quotient, an edge means some pair in the two orbits is adjacent.
    # All allowed cop vertices are singleton orbits.
    full = [(i,a,b) for a in range(m) for i in range(k) for b in range(m) if a!=b]
    def rep(v):
        i,a,b = v
        return (i, a if a<fixed else fixed, b if b<fixed else fixed+int(a>=fixed))
    V = list(dict.fromkeys(map(rep, full)))
    ix = {v:i for i,v in enumerate(V)}
    ids = [ix[rep(v)] for v in full]
    n = len(V)
    B = [0]*n
    T = [[[0]*n for _ in range(16)] for t in range(4)]
    for u,(i,a,b) in enumerate(V):
        for v,(j,c,e) in zip(ids,full):
            d = min((i-j)%k,(j-i)%k)
            if a == c:
                if d == 1:
                    B[u] |= 1<<v
            else:
                t = 0 if a==e and b==c else 1 if b==e else 2 if a==e or b==c else 3
                T[t][1<<d][u] |= 1<<v
    for tab in T:
        for h in range(1,16):
            if h & (h-1):
                tab[h] = [x|y for x,y in zip(tab[h & -h],tab[h & (h-1)])]
    def graph(h):
        return [a|b|c|d|e for a,b,c,d,e in zip(B,*(T[t][h>>(4*t)&15] for t in range(4)))]
    return V,ix,graph

W4 = world(4,4)
W5 = world(5,5)
W8 = world(8,4)
# Any consecutive robber positions involve at most four non-fixed labels:
# the quotient W8 allows all robber moves at every m, even m > 8.
def path_test(W,m):
    V,ix,graph = W
    U = (1<<len(V))-1
    R = [sum(1<<u for u,(_,a,b) in enumerate(V) if a<=s and b<=s+(a==s))
         for s in range(m+1)]
    L = [max(a,b)+1 for _,a,b in V]
    def search(h):
        A = graph(h)
        @lru_cache(32768)
        def dfs(left,P,T,s):
            if not P or T.bit_count() < left-1:
                return None
            if left==1:
                return (next(bits(P)),)
            for w in bits(P & R[s]):
                N = A[w] & T
                if N:
                    p = dfs(left-1,N,T & ~N,max(s,L[w]))
                    if p is not None:
                        return (w,)+p
            return None
        p = dfs(k-1,A[0],U & ~(1|A[0]),2)
        dfs.cache_clear()
        if p is not None:
            p = (0,)+p
            assert len(set(p))==k and all(bool(A[p[i]]>>p[j]&1)==(j==i+1)
                                            for i,j in combinations(range(k),2))
            return tuple(V[u] for u in p)
    return search

path5 = path_test(W5,5)
p5 = {h:path5(h) for h in masks}
print("k=7 at m=5:",Counter("P7" if p else "P7-free" for p in p5.values()),flush=True)
print("new path example:",next(((f"{h:04x}",p) for h,p in p5.items() if p),None),flush=True)

def game(W,h):
    V,ix,graph = W
    n = len(V)
    U = (1<<n)-1
    A = graph(h)
    C = [b|1<<v for v,b in enumerate(A)]
    F = [v for v,(_,a,b) in enumerate(V) if a<4 and b<4]
    coverers = [sum(1<<v for v in F if C[v]>>r & 1) for r in range(n)]
    order = sorted(range(n),key=lambda r:coverers[r].bit_count())

    @lru_cache(None)
    def cover(S,left):
        if not S:
            return ()
        if left==1:
            good = (1<<n)-1
            for r in bits(S):
                good &= coverers[r]
                if not good:
                    return None
            return (next(bits(good)),)
        r = next(r for r in order if S>>r & 1)
        for v in sorted(bits(coverers[r]), key=lambda v:-(C[v]&S).bit_count()):
            q = cover(S & ~C[v],left-1)
            if q is not None:
                return (v,)+q
    q = cover(U & ~C[0],3)
    cover.cache_clear()
    if q is not None:
        D = (0,)+q
        assert all(any(C[c]>>r & 1 for c in D) for r in range(n))
        return "dominating",tuple(V[c] for c in D)

    # In these schedules the initial placement is fixed, but its response
    # may depend on the robber. Each cop only changes its layer by -1,0,+1.
    layouts = list((0,)+t for t in combinations(range(1,k),3))
    layouts += [(0,0,1,3),(0,0,2,4),(0,1,1,4),(0,0,0,1),(0,0,0,0)]
    pairs = [((0,1),)*4, ((0,1),(0,1),(1,0),(1,0)),
             ((0,1),(1,0),(2,0),(3,0)), ((0,1),(0,2),(0,3),(1,0)),
             ((0,1),(1,2),(2,3),(3,0)), ((0,1),(0,2),(1,0),(1,2))]
    for pat in pairs:
        for layers in layouts:
            start = tuple(ix[(i,a,b)] for i,(a,b) in zip(layers,pat))
            a,b,c,d = start
            S = U & ~(C[a]|C[b]|C[c]|C[d])
            targeted = {r:None for r in bits(S)}
            moves = [[ix[((i+j)%k,a,b)] for j in (0,-1,1)] for i,(a,b) in zip(layers,pat)]
            for end in product(*moves):
                a,b,c,d = end
                miss = U & ~(C[a]|C[b]|C[c]|C[d])
                for r in tuple(bits(S)):
                    if not C[r] & miss:
                        S ^= 1<<r
                        targeted[r] = end
                if not S:
                    for r,end2 in targeted.items():
                        assert all(C[u]>>v & 1 for u,v in zip(start,end2))
                        assert all(any(C[c]>>z & 1 for c in end2) for z in bits(C[r]))
                    return "two-turn",tuple(V[c] for c in start)
    return "unresolved",None

stats = Counter()
groups = defaultdict(list)
examples = {}
for h in masks:
    scope = "only m=4 needed" if p5[h] else "all m tested via quotient"
    how,ex = game(W4 if p5[h] else W8,h)
    stats[scope,how] += 1
    if ex:
        examples.setdefault((scope,how),(f"{h:04x}",ex))
    else:
        groups[scope].append(f"{h:04x}")
print("k=7 game certificates:",dict(stats))
print("first certificates in each class:",examples)
for g,L in groups.items():
    print(g,"unresolved:"," ".join(L))
```
