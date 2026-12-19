```python
from itertools import combinations_with_replacement, product
from functools import lru_cache
from collections import Counter, defaultdict

N = 7
ALL = 127
pc = int.bit_count
bits = [[i for i in range(N) if m >> i & 1] for m in range(128)]

# Each pair of consecutive vertices in a path is a heavy edge.
# 0 denotes the Y shore (heavy tails), 1 the X shore (heavy heads).
def components():
    ans = []
    for n in range(2, 7):
        for start in range(2 if n % 2 else 1):
            ans.append((f"P{n}:{start}", tuple(start ^ (i % 2) for i in range(n)),
                        tuple((i, i+1) for i in range(n-1))))
    for center in (0, 1):
        ans.append((f"K13:{center}", (center,) + (1-center,)*3,
                    ((0, 1), (0, 2), (0, 3))))
    return ans

def forests():
    for cs in combinations_with_replacement(components(), 3):
        colors = sum((c[1] for c in cs), ())
        if len(colors) != 14 or sum(colors) != 7:
            continue
        indexes = [0, 0]
        E, comps = [], []
        for name, cc, edges in cs:
            idx = []
            for color in cc:
                idx.append(indexes[color])
                indexes[color] += 1
            es = []
            for i, j in edges:
                if cc[i]:
                    i, j = j, i
                es.append(len(E))
                E.append((idx[i], idx[j]))
            comps.append(tuple(es))
        yield tuple(c[0] for c in cs), E, comps

def neighbors(E):
    H, T = [0]*7, [0]*7
    for a,b in E:
        H[a] |= 1 << b
        T[b] |= 1 << a
    return H,T

def unions(H):
    z = [0]*128
    for m in range(1,128):
        b = m & -m
        z[m] = z[m-b] | H[b.bit_length()-1]
    return z

def expansion_needs(un):
    # Rows U of one shore need |U|+3 distinct columns in I+A.
    # Subtract the known columns in the cross block.
    z = [0]*128
    for m in range(1,128):
        z[m] = max([pc(m)+3-pc(un[m])] + [z[m^(1<<i)] for i in bits[m]])
    return z

def margins(ds, m):
    return tuple(sorted((ds[i] for i in bits[m]), reverse=True))

@lru_cache(None)
def fit(inside, outside, forbidden_cols, other_cols):
    # Exact integral bipartite degree feasibility with one forbidden rectangle.
    # A row-subset min-cut need only use the largest demands in each class.
    for i in range(len(inside)+1):
        for j in range(len(outside)+1):
            if (sum(inside[:i])+sum(outside[:j]) >
                sum(min(d,j) for d in forbidden_cols)
                + sum(min(d,i+j) for d in other_cols)):
                return False
    return True

def gate_signatures(G):
    g,t = neighbors(G)
    ug,ut = unions(g),unions(t)
    eg,et = expansion_needs(ug),expansion_needs(ut)
    dr,dc = [4-pc(z) for z in g], [4-pc(z) for z in t]
    rt = sum(1<<v for v in range(7) if pc(g[v])>1)
    rh = sum(1<<v for v in range(7) if pc(t[v])>1)
    out = defaultdict(set)
    for I,J in product(range(128),repeat=2):
        if ug[I] & J:
            continue
        if I and J and ((rt and I != rt) or (rh and J != rh)):
            continue
        out[pc(I),pc(J)].add((margins(dr,I),margins(dr,ALL^I),
                               margins(dc,J),margins(dc,ALL^J),eg[I],et[J]))
    return out

G0 = [(0,0),(1,1),(2,2)]
gates = {n:gate_signatures(G0+[e]) for n,e in
         [('matching',(3,3)),('repeat-tail',(0,3)),('repeat-head',(3,0)),
          ('joined-repeats',(0,1))]}

def component_allocations(E, es):
    # Per slack line 9 zeros are available. Each edge consumes 10 in total.
    # At a leaf at least 2 zeros are unused. In a tree the unused counts
    # determine |L| on every edge uniquely, by summing on its tail side.
    adj = defaultdict(set)
    for e in es:
        a,b = E[e]
        adj[a].add(7+b)
        adj[7+b].add(a)
    vs = sorted(adj)
    lo = [2*(len(adj[v])==1) for v in vs]
    free = 10-len(vs)-sum(lo)
    assert free >= 0
    sides = []
    for e in es:
        a,b = E[e]
        seen, todo = {7+b,a}, [a]
        while todo:
            u = todo.pop()
            for v in adj[u]-seen:
                seen.add(v)
                todo.append(v)
        sides.append([vs.index(v) for v in seen-{7+b}])
    for bag in combinations_with_replacement(range(len(vs)),free):
        u = lo[:]
        for i in bag:
            u[i] += 1
        yield tuple(1+len(s)+sum(u[i] for i in s) for s in sides)

def possible_sizes(E, sig):
    H,T = neighbors(E)
    uh,ut = unions(H),unions(T)
    eh,et = expansion_needs(uh),expansion_needs(ut)
    dh,dt = [5-pc(z) for z in H],[5-pc(z) for z in T]
    hmar = [(margins(dh,m),margins(dh,ALL^m)) for m in range(128)]
    tmar = [(margins(dt,m),margins(dt,ALL^m)) for m in range(128)]
    sizes = [set() for _ in E]
    pure = [set() for _ in E]
    ix = {ab:e for e,ab in enumerate(E)}
    for A in range(1,128):
        for B in range(1,128):
            h = uh[A] & B
            if pc(h)!=1:
                continue
            b = h.bit_length()-1
            t = T[b] & A
            if pc(t)!=1:
                continue
            a = t.bit_length()-1
            e = ix[a,b]
            # In I+A, row side = A (Y) plus I (X);
            # column side = B (X) plus J (Y). The two within-shore
            # diagonal matchings imply 5 <= |I|+|B| <= 7.
            for ib in (5,6,7):
                i,j = ib-pc(B),12-ib-pc(A)
                s = pc(A)+i
                if not (0<=i<=7 and 0<=j<=7 and 2<=s<=10):
                    continue
                if eh[A]>7-j or et[B]>7-i:
                    continue
                # L minus the pivot row must cover every column outside R.
                # Dually R minus the pivot column covers every row outside L.
                uncovered_x = pc((ALL^B) & ~uh[A^t])
                uncovered_y = pc((ALL^A) & ~ut[B^h])
                for ri,ro,cj,co,ei,ej in sig.get((i,j),()):
                    if ei>7-pc(B) or ej>7-pc(A):
                        continue
                    if uncovered_x>sum(ri) or uncovered_y>sum(cj):
                        continue
                    if not fit(ri,ro,*tmar[B]) or not fit(cj,co,*hmar[A]):
                        continue
                    sizes[e].add(s)
                    if i==0 or j==0:
                        pure[e].add(s)
                    break
    return sizes,pure

inventory = list(forests())
print("Balanced oriented forest types:",len(inventory))
total = Counter()
for names,E,comps in inventory:
    alloc = [list(component_allocations(E,es)) for es in comps]
    row = {}
    for g,sig in gates.items():
        sizes,pure = possible_sizes(E,sig)
        ways = 1
        min_mixed = 0
        for es,options in zip(comps,alloc):
            good = [ss for ss in options if all(s in sizes[e] for e,s in zip(es,ss))]
            ways *= len(good)
            if good:
                min_mixed += min(sum(s not in pure[e] for e,s in zip(es,ss)) for ss in good)
        row[g] = (ways,min_mixed if ways else None)
        total[g] += ways
    print(names,row,flush=True)
print("Totals of locally feasible labeled unused-zero allocations:",dict(total))
```
