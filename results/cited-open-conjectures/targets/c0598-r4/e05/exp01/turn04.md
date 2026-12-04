```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import cache
from pathlib import Path
from time import monotonic

previous = Path("/home/runner/work/_temp/w/forced-c6-_4svhao2/masks.py")
if previous.is_file():
    exec(compile(previous.read_text(), str(previous), "exec"))
    gates = {m for m in bits(types(H)) if m and (types(append(H,m)) >> 64) & 1}
    easy = gates - orbit(9) - orbit(21)
    print("Neither opposite-pair nor alternating-triple gateway:",
          Library().play(easy), flush=True)
else:
    def bits(s):
        while s:
            b = s & -s
            yield b.bit_length()-1
            s ^= b
    def append(g,m):
        return tuple(a | (((m>>v)&1)<<len(g)) for v,a in enumerate(g)) + (m,)
    def code(g,S):
        return sum(((g[v]>>w)&1)<<i for i,(v,w) in enumerate(combinations(S,2)))
    H = tuple((1<<((v-1)%6)) | (1<<((v+1)%6)) for v in range(6))
    b1,b2 = {},{}
    for p in permutations(range(6)):
        if p[0] < p[-1]:
            a = [0]*6
            for v,w in zip(p,p[1:]):
                a[v] |= 1<<w
                a[w] |= 1<<v
            b1.setdefault(code(a,range(5)),set()).add(a[5])
            if a[4]&32:
                b2.setdefault((code(a,range(4)),a[4]&15),set()).add(a[5]&15)
    @cache
    def classes(n,S):
        cl = [0]*(1<<len(S))
        for m in range(1<<n):
            cl[sum(((m>>v)&1)<<i for i,v in enumerate(S))] |= 1<<m
        return cl
    @cache
    def types(g):
        ok = (1<<(1<<len(g)))-1
        for S in combinations(range(len(g)),5):
            for m in b1.get(code(g,S),()):
                ok &= ~classes(len(g),S)[m]
        return ok
    @cache
    def maskedges(g):
        n = len(g)
        ok = types(g)
        e = [ok if (ok>>m)&1 else 0 for m in range(1<<n)]
        for S in combinations(range(n),4):
            h,c = code(g,S),classes(n,S)
            for x in range(16):
                ban = sum(c[y] for y in b2.get((h,x),()))
                if ban:
                    for m in bits(c[x]&ok):
                        e[m] &= ~ban
        return tuple(e)

# In the fixed input graph the cops may use an existing gateway and one
# of its zero neighbors even before the robber visits either vertex.
# Hold those two witnesses permanently. A third, temporary name can be
# assigned to the visible robber and recycled whenever no cop occupies it.
def pinned(gate):
    g0 = append(append(H,gate),64)
    k = len(g0)
    full = (1<<k)-1
    assert (types(append(H,gate)) >> 64)&1
    masks = tuple(bits(types(g0)))
    # Quotient temporary names by cycle symmetries fixing both witnesses.
    sym = []
    for a,d in product(range(6),(1,-1)):
        p = tuple((a+d*i)%6 for i in range(6))+(6,7)
        if sum(1<<p[v] for v in bits(gate)) == gate:
            sym.append(p)
    def image(m,p):
        return sum(1<<p[v] for v in bits(m))
    rep = {m:min(image(m,p) for p in sym) for m in masks}
    perm = {m:next(p for p in sym if image(m,p)==rep[m]) for m in masks}
    reps = sorted(set(rep.values()))
    boards = [g0]+[append(g0,m) for m in reps]
    lookup = {m:i+1 for i,m in enumerate(reps)}
    baseP = tuple(combinations_with_replacement(range(k),3))
    pos,ids,adj,moves,W = [],[],[],[],[]
    for g in boards:
        n = len(g)
        U = (1<<n)-1
        ok = types(g)
        A = [a|(1<<i) for i,a in enumerate(g)]+[0]*(1<<n)
        e = maskedges(g)
        for m in bits(ok):
            A[n+m] = m | ((e[m]|(1<<m))<<n)
            for v in bits(m):
                A[v] |= 1<<(n+m)
        P = tuple(combinations_with_replacement(range(n),3))
        ix = {C:i for i,C in enumerate(P)}
        M = []
        for C in P:
            M.append(tuple(sorted({ix[tuple(sorted(t))] for t in product(
                *(tuple(bits(A[v]&U)) for v in C))})))
        universe = U | (ok<<n)
        pos.append(P)
        ids.append(ix)
        adj.append(A)
        moves.append(M)
        W.append([universe & ~(A[a]|A[b]|A[c]) for a,b,c in P])
    # For every assignment to the temporary name, store the target state
    # after relabeling, and copy any win back to both old-name adjacency bits.
    target = {}
    baseix = []
    for j in range(len(boards)):
        baseix.append(tuple(ids[j][C] for C in baseP))
    for C in baseP:
        out = []
        for m in masks:
            j = lookup[rep[m]]
            q = tuple(sorted(perm[m][v] for v in C))
            out.append((1<<m,j,ids[j][q]))
        target[C] = out
    def closure(L):
        for i,C in enumerate(baseP):
            ban = sum(b for b,j,t in target[C] if not L[j][t] & (1<<k))
            if ban:
                L[0][baseix[0][i]] &= ~(ban<<k)
                both = (ban | (ban<<(1<<k))) << (k+1)
                for j in range(1,len(boards)):
                    L[j][baseix[j][i]] &= ~both
    closure(W)
    profiles = []
    for mid in range(6):
        C = tuple(sorted(((mid-1)%6,mid,(mid+1)%6)))
        r = (mid+3)%6
        Ds = [tuple(sorted(((mid-2)%6,mid,(mid+2)%6))),
              tuple(sorted(((mid-2)%6,(mid-1)%6,mid))),
              tuple(sorted((mid,(mid+1)%6,(mid+2)%6)))]
        profiles.append((ids[0][C],r,[ids[0][D] for D in Ds]))
    ranks = [[None]*4 for _ in profiles]
    print("Pinned",gate,"admissible extra masks",len(masks),"orbits",len(reps),
          "initial safe states",sum(s.bit_count() for l in W for s in l),flush=True)
    for turn in range(2,81):
        T = []
        for j,L in enumerate(W):
            near = []
            memo = {0:0}
            for s in L:
                if s not in memo:
                    b = 0
                    for t in bits(s):
                        b |= adj[j][t]
                    memo[s] = b
                near.append(memo[s])
            if j==0:
                for i,(_,r,ds) in enumerate(profiles):
                    for z,t in enumerate(ds,1):
                        if ranks[i][z] is None and not near[t] & (1<<r):
                            ranks[i][z] = turn
            nxt = []
            for t,s in enumerate(L):
                for u in moves[j][t]:
                    s &= near[u]
                    if not s:
                        break
                nxt.append(s)
            T.append(nxt)
        closure(T)
        for i,(u,r,ds) in enumerate(profiles):
            if ranks[i][0] is None and not T[0][u] & (1<<r):
                ranks[i][0] = turn
        if W==T:
            break
        W = T
    print("Pinned",gate,"fixed at",turn,"ranks by middle vertex: optimal,pincer,left,right",
          ranks,"base placements winning for all robber types",sum(s==0 for s in W[0]),
          "total surviving states",sum(s.bit_count() for l in W for s in l),flush=True)
    for i,(u,r,ds) in enumerate(profiles):
        if i in (0,1,2):
            print("  middle",i,"surviving pincer replies: named v or external full mask",
                  [("v",t) if t<k else ("m",t-k)
                   for t in bits(W[0][ds[0]] & adj[0][r])],flush=True)

for m in (9,21):
    pinned(m)
```
