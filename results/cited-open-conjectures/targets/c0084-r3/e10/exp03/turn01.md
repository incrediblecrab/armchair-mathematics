```python
from collections import Counter

def search(p, braid, bound=20):
    # Row-major matrices; step(M,s) is right multiplication by s.
    def step(M, s):
        a,b,c,d,e,f,g,h,i = M
        if s == 0:
            return (-a,b+a,c,-d,e+d,f,-g,h+g,i)
        if s == 1:
            return (a+3*b,-b,c+b,d+3*e,-e,f+e,g+3*h,-h,i+h)
        return (a,b+p*c,-c,d,e+p*f,-f,g,h+p*i,-i)

    ident = (1,0,0,0,1,0,0,0,1)
    mats, index = [ident], {ident: 0}
    words, lengths, parents, last, right = [""], [0], [-1], [-1], []
    for u, M in enumerate(mats):
        row = []
        for s in range(3):
            N = step(M,s)
            v = index.get(N, -1)
            if v == -1 and lengths[u] < bound:
                v = index[N] = len(mats)
                mats.append(N)
                words.append(words[u] + "abc"[s])
                lengths.append(lengths[u] + 1)
                parents.append(u)
                last.append(s)
            row.append(v)
        right.append(row)

    n = len(mats)
    maximal = []
    down, covers, eligible_up = [], [], [[] for _ in range(n)]
    for y, M in enumerate(mats):
        descents = []
        for s,v in enumerate(right[y]):
            negative = all(q <= 0 for q in M[s::3])
            assert negative == (v >= 0 and lengths[v] < lengths[y])
            descents.append(negative)
        maximal.append(descents[0] and descents[1])
        if y:
            u, s = parents[y], last[y]
            # One entry per deleted position, in order, even if not reduced.
            D = tuple(right[v][s] for v in down[u]) + (u,)
        else:
            D = ()
        assert len(set(D)) == lengths[y]
        assert all(v >= 0 and lengths[v] < lengths[y] for v in D)
        down.append(D)
        covers.append(tuple(v for v in D if lengths[v]+1 == lengths[y]))
        if maximal[y]:
            for x in D:
                if maximal[x]:
                    eligible_up[x].append(y)

    def ideal(w):
        seen, stack = {w}, [w]
        while stack:
            for v in covers[stack.pop()]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        return seen

    def label(x,y):
        j = down[y].index(x)
        prefix = words[y][:j]
        return prefix + words[y][j] + prefix[::-1]

    hist, first_length = Counter(), {}
    pairs = zeros = without_cover = 0
    best, example = float("inf"), None
    for w in range(n):
        if not maximal[w]:
            continue
        L, I = lengths[w], ideal(w)
        degree = {u:lengths[u] for u in I}
        for v in I:
            for u in down[v]:
                degree[u] += 1
        assert min(degree.values()) >= L and degree[w] == L
        assert all(degree[right[u][s]] == degree[u] for u in I for s in (0,1))

        witness = {u:u for u in I if degree[u] > L}
        for v in sorted(I, reverse=True):  # BFS IDs are ordered by length.
            if v in witness:
                for u in covers[v]:
                    witness.setdefault(u, witness[v])

        for x in sorted(I):
            if not maximal[x]:
                continue
            pairs += 1
            if degree[x] != L:
                continue
            zeros += 1
            if x not in witness:
                continue
            images = [y for y in eligible_up[x] if y in I]
            detectors = [y for y in images if degree[y] > L]
            k = len(detectors)
            hist[k] += 1
            first_length.setdefault(k, L)
            without_cover += not any(lengths[y] == lengths[x]+1 for y in detectors)
            if k < best:
                z = witness[x]
                assert x in ideal(z) and z in I and degree[z] > L
                all_up = [y for y in I if x in down[y]]
                assert len(all_up) == L-lengths[x]
                assert set(images) == {y for y in all_up if maximal[y]}
                best = k
                example = dict(
                    w=words[w], x=words[x], z=words[z], top_length=L,
                    degree_x=degree[x], degree_z=degree[z], all_up=len(all_up),
                    eligible_y_length_degree_left_label=[
                        (words[y],lengths[y],degree[y],label(x,y)) for y in images])
    print("m_bc", braid, "ball", n, "maximal_tops", sum(maximal),
          "comparable_maximal_pairs", pairs, "zero_pairs", zeros,
          "marked_zero_pairs", sum(hist.values()),
          "detectors_hist", dict(sorted(hist.items())),
          "first_top_length", dict(sorted(first_length.items())),
          "marked_without_positive_cover", without_cover, flush=True)
    print("minimum-detector example:", example, flush=True)

for p, braid in enumerate((3,4,6), start=1):
    search(p, braid)
```
