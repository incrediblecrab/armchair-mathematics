```python
from collections import defaultdict
from importlib.util import find_spec
from shutil import which

N, H = 42, 8
I = (1, 0, 0, 1)
S = ((1, 0, -3, -1), (-1, 0, 3, 1), (1, 1, 0, -1))
def mul(m, n):
    a,b,c,d = m
    e,f,g,h = n
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)
def step(g, i):
    a,b,m = g
    return (a + (m[1] if i == 0 else 0),
            b + (m[3] if i == 0 else 0), mul(m,S[i]))

# Fundamental coweight coordinates. The affine mirror is 3a+2b=1.
E = (0,0,I)
G, ix, length, word = [E], {E:0}, [0], [""]
layers, down = [[0]], [[]]
for n in range(1,N+1):
    level = []
    for p in layers[-1]:
        for i in range(3):
            g = step(G[p],i)
            if g in ix:
                continue
            j = ix[g] = len(G)
            G.append(g); length.append(n); level.append(j)
            word.append(word[p]+str(i))
            # Strong exchange: delete one letter, not necessarily reduced.
            ds = [p]
            for z in down[p]:
                k = ix[step(G[z],i)]
                if n-length[k] <= H:
                    ds.append(k)
            assert len(set(ds)) == len(ds)
            down.append(ds)
    layers.append(level)
up = [[] for _ in G]
for y,ds in enumerate(down):
    for x in ds:
        up[x].append(y)

stats = defaultdict(lambda: [0]*7)
example = None
for L in range(5,N+1):
    # A bit denotes a top of length L. Inclusion is propagated along covers.
    inc, pos, posnbr, above = {}, {}, {}, {}
    for j,w in enumerate(layers[L]):
        inc[w] = 1 << j
        pos[w] = posnbr[w] = above[w] = 0
    for h in range(1,min(H,L)+1):
        for x in layers[L-h]:
            inside = haspos = coverpos = twostep = higherpos = 0
            planes = []
            for y in up[x]:
                if length[y] > L:
                    continue
                mask = inc[y]
                if length[y] == L-h+1:
                    inside |= mask
                    coverpos |= pos[y]
                    twostep |= posnbr[y]
                    higherpos |= above[y]
                haspos |= pos[y]
                k = 0
                while mask and k < len(planes):
                    planes[k], mask = planes[k]^mask, planes[k]&mask
                    k += 1
                if mask:
                    planes.append(mask)
            eq, greater = inside, 0
            for k in reversed(range(max(len(planes),h.bit_length()))):
                p = planes[k] if k < len(planes) else 0
                if (h>>k)&1:
                    eq &= p
                else:
                    greater |= eq & p
                    eq &= ~p
            assert (eq|greater) == inside
            inc[x],pos[x],posnbr[x],above[x] = inside,greater,haspos,higherpos|greater
            if h < 5:
                continue
            misses = eq & higherpos & ~coverpos
            bad = eq & higherpos & ~haspos
            localbad = eq & twostep & ~haspos
            vals = (inside,eq,eq & higherpos,misses,eq & twostep,localbad,bad)
            for k,m in enumerate(vals):
                stats[h][k] += m.bit_count()
            if example is None and misses & haspos:
                bit = (misses & haspos) & -(misses & haspos)
                w = layers[L][bit.bit_length()-1]
                example = (word[w],word[x],
                           [(word[y],length[y]-length[x]) for y in up[x]
                            if length[y]<=L and pos[y]&bit])
print("bounded top length <=",N,"elements",len(G))
print("h: pairs, zero, zero-with-positive-above, of-those-no-positive-cover,"
      " zero-with-cover-then-edge-to-positive, two-edge-failures, all-failures")
for h,row in sorted(stats.items()):
    print(h,*row)
print("first cover-only near miss (w,x,positive detectors with rises):",example)
print("unbounded-query backends:",
      {k:find_spec(k) is not None for k in ("islpy","z3","numba")},
      {k:which(k) for k in ("c++","g++","z3","isl")})
```
