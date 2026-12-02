```python
from collections import Counter
import numpy as np

def rotation(F):
    n = 1 + max(map(max, F))
    nxt = [{} for _ in range(n)]
    for a, b, c in F:
        for x, y, z in ((a,b,c), (b,c,a), (c,a,b)):
            assert y not in nxt[x]
            nxt[x][y] = z
    R = []
    for D in nxt:
        a = min(D)
        row = [a]
        while D[row[-1]] != a:
            row.append(D[row[-1]])
        assert len(row) == len(D)
        R.append(tuple(row))
    return R

def rooted(R, a, b, sign):
    order, parent, index = [a], {a:b}, {a:0}
    out = []
    for v in order:
        ns = R[v]
        i = ns.index(parent[v])
        row = []
        for j in range(len(ns)):
            u = ns[(i + sign*j) % len(ns)]
            if u not in index:
                index[u] = len(order)
                order.append(u)
                parent[u] = v
            row.append(index[u])
        out.append(tuple(row))
    return tuple(out)

def canonical(R):
    m = min(map(len, R))
    return min(rooted(R,a,b,s) for a in range(len(R)) if len(R[a]) == m
               for b in R[a] for s in (-1,1))

def children(F, R):
    w = len(R)
    for v, ns in enumerate(R):
        d = len(ns)
        for i in range(d):
            for j in range(i+2, d):
                if j-i == d-1:
                    continue
                moved = {(ns[k],ns[k+1]) for k in range(i,j)}
                T = []
                for f in F:
                    if v in f:
                        k = f.index(v)
                        a,b = f[(k+1)%3],f[(k+2)%3]
                        if (a,b) in moved:
                            T.append((w,a,b))
                            continue
                    T.append(f)
                yield T + [(v,ns[i],w),(v,w,ns[j])]

def sectors(R):
    for d, rim in enumerate(R):
        k = len(rim)
        if k < 5:
            continue
        for i,h in enumerate(rim):
            for s in (1,-1):
                port = [h] + [rim[(i+s*j)%k] for j in (1,2,-1,-2)]
                if port[2] in R[h] or port[4] in R[h]:
                    continue
                order = port + sorted(set(range(len(R))) - set(port) - {d})
                ix = {v:i for i,v in enumerate(order)}
                G = [tuple(ix[u] for u in R[v] if u != d) for v in order]
                assert min(map(len,G)) >= 3 and len(set(port)) == 5
                yield rooted(R,d,h,s), G

colors = {}
bit = np.array([1,2,4,8], dtype=np.uint8)
good = np.array([i.bit_count() >= 3 for i in range(16)])
def joint(G):
    n = len(G)
    if n not in colors:
        t = np.arange(4**(n-1), dtype=np.uint32)
        C = [np.zeros(len(t), dtype=np.uint8)]
        C += [((t >> (2*i)) & 3).astype(np.uint8) for i in range(n-1)]
        colors[n] = C, [bit[x] for x in C]
    C,B = colors[n]
    valid = np.ones(len(C[0]), dtype=bool)
    masks = []
    for v,ns in enumerate(G):
        m = B[ns[0]].copy()
        for u in ns[1:]:
            m |= B[u]
        if v < 5:
            masks.append(m)
        else:
            valid &= good[m]
    lr = 64*C[1] + 16*C[2] + 4*C[3] + C[4]
    rows = lr[valid].astype(np.uint32)
    for j,m in enumerate(masks):
        rows |= m[valid].astype(np.uint32) << (8+4*j)
    return int(valid.sum()), np.unique(rows)

# For each nonhub seam position, choose which incident sector supplies
# three colors. Keep the hub's actual mask, including all its submasks
# as lower bounds, so intersections across different sectors are sound.
roles = [(1,2),(1,4),(3,2),(3,4)]
def transfers(rows):
    lr = rows & 255
    m = [(rows >> (8+4*j)) & 15 for j in range(5)]
    out = []
    for a,b in roles:
        sel = good[m[a]] & good[m[b]]
        T = np.zeros((256,16), dtype=bool)
        T[lr[sel],m[0][sel]] = True
        for t in (1,2,4,8):
            for q in range(16):
                if not q&t:
                    T[:,q] |= T[:,q|t]
        out.append(T)
    return out

def transitions(T):
    A = [[] for _ in range(16)]
    for lr,avail in enumerate(T):
        for q in np.flatnonzero(avail).tolist():
            if not any(avail[q|b] for b in (1,2,4,8) if not q&b):
                A[lr//16].append((lr%16,q))
    return A

def loops(A,start,lengths):
    dp = {(start,0): ()}
    ans = {}
    for k in range(1,max(lengths)+1):
        nxt = {}
        for (u,m),path in dp.items():
            for v,q in A[u]:
                key = (v,m|q)
                if key not in nxt:
                    nxt[key] = path + ((v,q),)
        dp = nxt
        if k in lengths:
            ans[k] = next((p for (v,m),p in dp.items()
                           if v == start and m.bit_count() >= 3), None)
    return ans

F0 = []
for i in range(4):
    a,b = 2+i,2+(i+1)%4
    F0.extend([(0,a,b),(1,b,a)])
level = [F0]
common = [np.ones((256,16), dtype=bool) for _ in roles]
total = Counter()
for n in range(6,11):
    found, nextlevel = set(), {}
    cnt = Counter()
    for F in level:
        R = rotation(F)
        assert len(R) == n and len(F) == 2*n-4
        for key,G in sectors(R):
            if key in found:
                continue
            found.add(key)
            num,rows = joint(G)
            cnt["sectors"] += 1
            cnt["offport_assignments"] += num
            cnt["distinct_joint_rows_summed"] += len(rows)
            for i,T in enumerate(transfers(rows)):
                common[i] &= T
        if n < 10:
            for T in children(F,R):
                key = canonical(rotation(T))
                if key not in nextlevel:
                    nextlevel[key] = T
    print("sphere_order", n, "spheres", len(level), dict(cnt), flush=True)
    total.update(cnt)
    level = list(nextlevel.values())

print("total", dict(total))
for role,T in zip(roles,common):
    A = transitions(T)
    print("responsible_positions",role,"common_word_pairs",
          int(T[:,0].sum()),"maximal_hub_transitions",sum(map(len,A)))
    # The five starts represent all ordered color pairs up to a
    # permutation fixing hub color 0. A common start allows concatenation.
    for start in (0,1,4,5,6):
        cert = loops(A,start,(3,4,5,7,9))
        if any(p is not None for p in cert.values()):
            print("start",divmod(start,4),"closed_lengths",
                  [k for k,p in cert.items() if p is not None])
            if all(cert[k] is not None for k in (3,4,5)):
                print("generating_cycles",
                      {k:[(divmod(v,4),q) for v,q in cert[k]]
                       for k in (3,4,5)})
                break
```
