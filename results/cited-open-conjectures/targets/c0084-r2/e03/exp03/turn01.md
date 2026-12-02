```python
from collections import Counter, defaultdict

def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def experiment(name, A, bound, fold):
    # Store w^{-1} on the simple-root basis. Appending s changes just row s.
    identity = ((1,0,0), (0,1,0), (0,0,1))
    matrices, index = [identity], {identity: 0}
    words, length, parent, last, right = [""], [0], [-1], [-1], []
    for v, M in enumerate(matrices):
        row = []
        for s in range(3):
            r = tuple(M[s][k] - sum(A[s][j]*M[j][k] for j in range(3))
                      for k in range(3))
            P = M[:s] + (r,) + M[s+1:]
            t = index.get(P, -1)
            if t == -1 and length[v] < bound:
                t = len(matrices)
                index[P] = t
                matrices.append(P)
                words.append(words[v] + str(s))
                length.append(length[v]+1)
                parent.append(v)
                last.append(s)
            row.append(t)
        right.append(row)
    n = len(words)

    def evaluate(word):
        v = 0
        for s in word:
            v = right[v][int(s)]
            assert v >= 0
        return v

    bit = [1 << i for i in range(n)]
    desc = [sum(1 << s for s,t in enumerate(row) if 0 <= t < v)
            for v,row in enumerate(right)]
    maximal = [0]*8
    for v in range(n):
        for k in range(8):
            if desc[v] & k == k:
                maximal[k] |= bit[v]

    # Every single deletion of a reduced word, not just reduced deletions.
    # For word V.s the endpoints are V and (deletion of V).s.
    down, up, ideal = [()], [0]*n, [1]
    for v in range(1,n):
        h,s = parent[v],last[v]
        ends = (h,) + tuple(right[t][s] for t in down[h])
        assert len(set(ends)) == length[v] and all(0 <= t < v for t in ends)
        down.append(ends)
        I = bit[v]
        for t in ends:
            up[t] |= bit[v]
            if length[t] == length[v]-1:
                I |= ideal[t]
        ideal.append(I)

    base = evaluate("1212" if name == "C" else "121212") if name in ("C","G") else -1
    patterns = []
    if fold:
        for p in range(n):
            if length[p] > 5:
                break
            x = right[p][1]
            u = right[x][0]
            z = right[u][1]
            if length[z] == length[p]+3:
                assert up[x] & bit[u] and not up[x] & bit[z]
                patterns.append((p,x,u,z))

    stats, detects, gaps = defaultdict(Counter), defaultdict(Counter), defaultdict(Counter)
    old_hyper, signals, rises = Counter(), Counter(), Counter()
    best, failures = {}, {}
    fold_btops = fold_hit = 0
    degree = [0]*n

    def snapshot(w,x,z,k,p=None,u=None):
        # Independent subword construction of this ideal; verify every degree
        # printed below by testing the downward deletions of its vertices.
        S = {0}
        for s in words[w]:
            S |= {right[t][int(s)] for t in S}
        assert sum(bit[t] for t in S) == ideal[w]
        def endpoints(v):
            return sorted(t for t in S if v in down[t])
        def checked(v):
            a = endpoints(v)
            assert len(a)+len(down[v]) == degree[v]
            return (words[v] or "e",degree[v])
        ys = endpoints(x)
        out = dict(w=words[w], L=length[w], ideal_size=len(S),
                   K="".join(str(s) for s in range(3) if k >> s & 1),
                   x=checked(x), witness=checked(z),
                   eligible=[checked(y) for y in ys if desc[y] & k == k],
                   upward_from_x=[words[t] for t in ys],
                   upward_from_witness=[words[t] for t in endpoints(z)])
        if p is not None:
            out.update(p=words[p] or "e", u=checked(u))
        return out

    for w in range(n):
        L = length[w]
        full = len(set(words[w])) == 3
        group = None
        if name in ("C","G") and desc[w] & 6 == 6:
            ld = desc[evaluate(words[w][::-1])]
            group = "affine-spherical" if ld & 6 == 6 else "affine-logged"
        if name == "H" and full and L <= 12 and desc[w] & 2:
            group = "hyper-logged"
        matches = []
        if fold and full and L <= 18 and desc[w] & 2:
            fold_btops += 1
            matches = [r for r in patterns if ideal[w] & bit[r[3]]]
            fold_hit += bool(matches)
        if group is None and not matches:
            continue

        I = ideal[w]
        vertices = list(indices(I))
        pos = above = 0
        for v in vertices:
            degree[v] = length[v] + (up[v] & I).bit_count()
            assert degree[v] >= L
            if degree[v] > L:
                pos |= bit[v]
                above |= ideal[v]

        def test(label,x,p=None,u=None,z=None):
            k = desc[x] & desc[w]
            C = stats[label]
            C["pairs"] += 1
            if degree[x] != L:
                return
            C["zero"] += 1
            if not (above & bit[x]):
                return
            C["zero_with_positive_above"] += 1
            good = up[x] & maximal[k] & pos
            ng = good.bit_count()
            detects[label][ng] += 1
            gaps[label][min((length[y]-length[x] for y in indices(good)), default=-1)] += 1
            if group == "hyper-logged" and label == group and desc[x] & 2:
                old_hyper[(k,ng)] += 1
            if not good:
                C["fail"] += 1
                if label not in failures:
                    witness = z if z is not None and degree[z] > L else next(
                        y for y in indices(pos) if ideal[y] & bit[x])
                    failures[label] = snapshot(w,x,witness,k,p,u)
            if label == "fold" and degree[z] > L:
                signals[(k,ng)] += 1
                score = (ng,L,(up[x] & maximal[k] & I).bit_count(),length[x])
                if "fold" not in best or score < best["fold"][0]:
                    best["fold"] = (score,snapshot(w,x,z,k,p,u))

        if group:
            stats[group]["tops"] += 1
            for x in vertices:
                test(group,x)
                if group == "affine-logged" and x == base:
                    test("logged-base-calibration",x)
                if group == "hyper-logged" and desc[x] & 2:
                    test("logged-b-calibration",x)
        if matches:
            stats["fold"]["tops"] += 1
            for p,x,u,z in matches:
                assert degree[u] == degree[z]
                if degree[z] > degree[x]:
                    rises[degree[x]-L] += 1
                test("fold",x,p,u,z)

    print(name, "ball",n, "bound",bound,flush=True)
    for label in sorted(stats):
        print(label,dict(stats[label]),"detecting-neighbor counts",dict(sorted(detects[label].items())),
              "minimum detecting length gaps",dict(sorted(gaps[label].items())))
    if old_hyper:
        print("previously critical hyper pairs by (K bitmask, surviving positive neighbors)",dict(old_hyper))
    if fold:
        print("fold: p count, full b-tops, matched tops",len(patterns),fold_btops,fold_hit,
              "strict rises by starting defect",dict(sorted(rises.items())),
              "zero-to-positive by (K bitmask, surviving positive neighbors)",dict(signals))
    if best:
        print("fold example",best["fold"][1])
    print("first failure per test",failures,flush=True)

for name,k,bound in (("C",2,24),("H",3,18),("Inf",4,18)):
    experiment(name,((2,-1,0),(-2,2,-1),(0,-k,2)),bound,True)
experiment("G",((2,0,-1),(0,2,-1),(-1,-3,2)),26,False)
```
