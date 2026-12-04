```python
from pathlib import Path
from itertools import combinations_with_replacement
from collections import Counter

lib = Path("/tmp/gateway_pair_mm11tjjc/gateway.py")
exec(compile(lib.read_text(), str(lib), "exec"))

def triangle_extension(A, M, name):
    # Start with two nonadjacent copies of the SAME hard gateway.
    # Add p in M_x-M_y and q in M_y-M_x to the robber component.
    # Their neighborhoods in the old component are otherwise arbitrary.
    n = len(A)
    full = (1 << n)-1
    old_comps = list(components(A, full ^ M))
    groups = [1 << i for i in bits(M)] + old_comps
    opts = [0]
    for g in groups:
        opts += [s | g for s in opts]
    assert len(opts) == len(set(opts))
    base = rooted(A, M, M)
    assert not pathnum(base, first=True)
    opts = [s for s in opts if not pathnum(add(base, s | (1 << n)), first=True)]
    print(name, "M", M, "complement_components", old_comps,
          "uniform_options_after_individual_P6", len(opts), flush=True)
    cnt = Counter()
    reps = {}
    for p,q in combinations_with_replacement(sorted(opts), 2):
        for edge in (0,1):
            H = add(add(A,p), q | (edge << n))
            h = len(H)
            F = (1 << h)-1
            if len(list(components(H,F))) != 1:
                continue
            cnt["connected"] += 1
            X,Y = M | (1 << n), M | (2 << n)
            G = rooted(H,X,Y)
            if pathnum(G,first=True):
                continue
            cnt["exact_P6_free"] += 1
            W,hist = game(G,h,2)
            if not hist[-1][1]:
                continue
            assert hist[-1][2] > 0
            cnt["all_rows_guarded"] += 1
            D = next(c for c in components(H,F^X) if c & (2 << n))
            E = next(c for c in components(H,F^Y) if c & (1 << n))
            wx = int(W[h,h]) & D
            wy = int(W[h+1,h+1]) & E
            touched = bool(wx or wy)
            cnt["touched_surviving_D"] += touched
            dom = next((t for t in combinations_with_replacement(range(len(G)),3)
                        if all(any(j==i or (G[i]>>j)&1 for i in t)
                               for j in range(len(G)))),None)
            cnt["dominating_triple"] += dom is not None
            key = (touched,dom is not None)
            if key not in reps:
                reps[key] = (p,q,edge,wx,wy,D,E,pathnum(G,5),pathnum(G,6),
                             hist,dom,game(G,len(G),3)[1])
    print("counts_unordered",dict(cnt),"representatives",reps,flush=True)

F = [e for e in combinations(range(6),2) if e[0]//2 != e[1]//2]
A = edgecore(F)
M = sum(1<<j for j,e in enumerate(F) if 0 in e)
triangle_extension(A,M,"edgecore_K222")

B = [(1<<((i+1)%6)) | (1<<((i-1)%6)) for i in range(6)]
for m in (42,82,100,73,896,1590,1307,1197,9298,5220,3145):
    B = add(B,m)
legal = single_masks(B)
hard = []
won = []
for m in legal:
    if any((w&m)==w for w in won):
        continue
    if game(add(B,m),len(B))[1][-1][2]:
        hard.append(m)
    else:
        won.append(m)
print("Graph II hard singles",hard,flush=True)
for m in hard:
    triangle_extension(B,m,"Graph_II")
```
