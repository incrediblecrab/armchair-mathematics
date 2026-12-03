```python
from collections import Counter

# Fundamental alcove 0 < Y < X < 1. Tuples encode (A,b): p -> Ap+b.
E = (1, 0, 0, 1, 0, 0)
S = [(-1, 0, 0, 1, 2, 0), (0, 1, 1, 0, 0, 0), (1, 0, 0, -1, 0, 0)]
def mul(g, h):
    a,b,c,d,p,q = g
    A,B,C,D,P,Q = h
    return (a*A+b*C, a*B+b*D, c*A+d*C, c*B+d*D, a*P+b*Q+p, c*P+d*Q+q)

# BFS gives true lengths and one reduced word. The extra layer resolves boundary descents.
G, idx, words, L = [E], {E:0}, [()], [0]
for v, g in enumerate(G):
    if L[v] == 25:
        break
    for i, s in enumerate(S):
        h = mul(g, s)
        if h not in idx:
            idx[h] = len(G)
            G.append(h)
            words.append(words[v]+(i,))
            L.append(L[v]+1)
N = L.index(25)
R = [[idx[mul(g,s)] for s in S] for g in G[:N]]
def product(word):
    v = 0
    for i in word:
        v = R[v][i]
    return v
def name(v):
    return ''.join(map(str, words[v])) or 'e'

# Left reflection label is the mirror n.p=k, conjugated by the undeleted prefix.
directions = [(1,0), (0,1), (1,-1), (1,1)]
simple_mirrors = [(1,0,1), (1,-1,0), (0,1,0)]
def label(prefix, i):
    a,b,c,d,p,q = G[prefix]
    n,m,k = simple_mirrors[i]
    u,v = a*n+b*m, c*n+d*m
    k += u*p+v*q
    if u < 0 or (u == 0 and v < 0):
        u,v,k = -u,-v,-k
    return directions.index((u,v)), k

ideals, down = [{0}], [{}]
for v in range(1,N):
    word = words[v]
    P = ideals[product(word[:-1])]
    ideals.append(P | {R[h][word[-1]] for h in P})
    edges, prefix = {}, 0
    for j,i in enumerate(word):
        h = product(word[:j]+word[j+1:])  # no reducedness filter
        edges[h] = label(prefix,i)
        prefix = R[prefix][i]
    assert len(edges) == L[v] and set(edges) <= ideals[v]
    assert all(L[h] < L[v] for h in edges)
    down.append(edges)

def embedding(u,v):
    # Positions of a reduced subword for u in the displayed word for v.
    pos = []
    for j in reversed(range(L[v])):
        h = R[u][words[v][j]]
        if L[h] < L[u]:
            pos.append(j+1)
            u = h
    assert u == 0
    return pos[::-1]

tot = Counter()
blocks = {}
samples = {}

for w in range(N):
    if set(words[w]) != {0,1,2} or [i for i in range(3) if L[R[w][i]] < L[w]] != [1]:
        continue
    I = ideals[w]
    up = {v:{} for v in I}
    D = {v:[0]*4 for v in I}
    for v in I:
        for h,lab in down[v].items():
            up[h][v] = lab
            D[v][lab[0]] += 1
            D[h][lab[0]] += 1
    q = {v:sum(D[v])-L[w] for v in I}
    assert all(q[v] == L[v]+len(up[v])-L[w] and q[v] >= 0 for v in I)
    mx = {v:max((v,R[v][1]), key=L.__getitem__) for v in I}
    assert all(mx[v] in I and q[v] == q[mx[v]] for v in I)

    B = {v for v in I if q[v] > 0}
    belowB = set().union(*(ideals[z] for z in B))
    c = Counter(tops=1, singular_tops=int(bool(B)))
    zero_max, clean = set(), set()
    projected = {}
    for x in sorted(I):
        if mx[x] != x:
            continue
        c['max_pairs'] += 1
        if q[x]:
            continue
        zero_max.add(x)
        c['zero_max'] += 1
        P = {mx[u] for u in up[x]}
        assert x not in P and len(P) == len(up[x])
        projected[x] = P
        if x in belowB:
            c['zero_max_with_positive_above'] += 1
        if not any(q[u] for u in P):
            clean.add(x)
            c['pass_projected_lookup'] += 1
            if x in belowB:
                c['counterexample_pairs'] += 1

    def snapshot(key,x,y,z):
        if key in samples:
            return
        data = dict(w=name(w), length=L[w], interval_size=len(I), z=name(z), degree_z=q[z]+L[w],
                    z_in_w=embedding(z,w))
        if x is not None:
            data.update(x=name(x), degree_x=q[x]+L[w], x_in_z=embedding(x,z),
                        upward_images_and_coset_maxima_and_degrees=[
                            (name(u), name(mx[u]), q[mx[u]]+L[w]) for u in sorted(up[x])])
        if y is not None:
            j,k = up[y][z]
            def offsets(v):
                return sorted(b for a,b in (*down[v].values(), *up[v].values()) if a == j)
            data.update(y=name(y), degree_y=q[y]+L[w], second_mirror=(directions[j],k),
                        parallel_offsets_at_y=offsets(y), parallel_offsets_at_z=offsets(z),
                        degrees_by_direction_y=D[y], degrees_by_direction_z=D[z])
            if x is not None:
                a,b = up[x][y]
                data['first_mirror'] = (directions[a],b)
        samples[key] = data

    for x in sorted(clean & belowB):
        z = min(z for z in B if x in ideals[z])
        snapshot('actual_counterexample',x,None,z)

    # Only now inspect second edges. Count each (w,y,z) once, irrespective of how
    # many maximal zero-defect predecessors x can supply the first edge.
    for y in sorted(I):
        for z,(j,k) in up[y].items():
            delta = D[z][j]-D[y][j]
            assert abs(delta) <= 1
            if delta == 1:
                c['parallel_plus_one_edges'] += 1
                if q[z] > q[y]:
                    c['parallel_plus_one_and_total_rises'] += 1
            if q[y] != 0 or q[z] == 0:
                continue
            c['zero_to_positive_edges'] += 1
            if delta != 1:
                continue
            c['parallel_zero_to_positive_edges'] += 1
            snapshot('parallel_zero_to_positive',None,y,z)
            pred = zero_max.intersection(down[y])
            if pred:
                c['parallel_second_edges_after_zero_max'] += 1
                snapshot('parallel_second_edge',min(pred),y,z)
            passed = clean.intersection(pred)
            if passed:
                c['parallel_second_edges_after_passing_lookup'] += 1
                snapshot('actual_parallel_counterexample',min(passed),y,z)
    tot.update(c)
    blocks.setdefault((L[w]-1)//6,Counter()).update(c)

keys = ('tops','singular_tops','max_pairs','zero_max','zero_max_with_positive_above',
        'pass_projected_lookup','counterexample_pairs','parallel_plus_one_edges',
        'parallel_plus_one_and_total_rises','zero_to_positive_edges',
        'parallel_zero_to_positive_edges','parallel_second_edges_after_zero_max',
        'parallel_second_edges_after_passing_lookup')
print("COLUMNS", *keys)
for b,c in sorted(blocks.items()):
    print(f"length {6*b+1}-{6*b+6}:", *(c[k] for k in keys))
print("TOTAL:", *(tot[k] for k in keys))
print("Direction order:", directions, "; mirror (n,k) means n.p=k. Embedding positions are 1-based.")
for key,data in samples.items():
    print(key, data)
```
