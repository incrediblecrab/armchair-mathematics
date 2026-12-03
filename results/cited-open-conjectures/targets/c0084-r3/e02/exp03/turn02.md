```python
from collections import Counter
from time import monotonic

# Extend only J={a,b}. Work with right cosets, retaining the actual group
# element at each end of every intercoset reflection, not just its coset.
start = monotonic()
H = 32                       # maximum length of the maximal top
R = H - 6                    # maximum length of its minimal representative
A = ((2,-3,0), (-1,2,-2), (0,-1,2))
S = "abc"
unit = [(1,0,0),(0,1,0),(0,0,1)]

# W_ab as maps j -> d + eps*j on Z/6. Keep shortest words as well.
def mul(g,h):
    return ((g[0]+g[1]*h[0]) % 6, g[1]*h[1])
def inv(g):
    return ((-g[1]*g[0]) % 6, g[1])
e = (0,1)
a,b = (0,-1),(1,-1)
dw = {e:""}
D = [e]
for g in D:
    for s,t in zip("ab",(a,b)):
        h = mul(g,t)
        if h not in dw:
            dw[h] = dw[g]+s
            D.append(h)
long = max(D, key=lambda g:len(dw[g]))
assert len(D)==12 and len(dw[long])==6
# For r_U with deletion r_L*k, the reflection sends r_L*w0 to r_U*k^-1*w0.
lift = {k:mul(inv(k),long) for k in D}
retain = {k: "".join(s for s,t in zip("ab",(a,b))
                     if len(dw[mul(lift[k],t)]) < len(dw[lift[k]])) or "-"
          for k in D}
assert [k for k in D if retain[k]=="ab"] == [e]

def reflect_weight(p,s):
    return tuple(p[j]-p[s]*A[j][s] for j in range(3))
def reflect_root(v,s):
    n = sum(A[s][j]*v[j] for j in range(3))
    return tuple(v[j] - (n if j==s else 0) for j in range(3))
def bits(z):
    while z:
        b0 = z & -z
        yield b0.bit_length()-1
        z ^= b0

# Orbit of omega_c (simple-coroot pairings). Left BFS gives minimal reps r.
wt = [(0,0,1)]
idx = {wt[0]:0}
roots = [(unit[0],unit[1])]  # r(alpha_a), r(alpha_b)
word, L, par = [""], [0], [None]
step, corr = [], []
layers = [[] for _ in range(R+1)]
for v,p in enumerate(wt):
    row,fix = [],[]
    layers[L[v]].append(v)
    for s in range(3):
        q = reflect_weight(p,s)
        if q not in idx and L[v] < R:
            idx[q] = len(wt)
            wt.append(q)
            roots.append(tuple(reflect_root(t,s) for t in roots[v]))
            word.append(S[s]+word[v])
            L.append(L[v]+1)
            par.append((v,s))
        u = idx.get(q,-1)
        row.append(u)
        # s*r_v = r_u*f. For a changing coset f=e; in a fixed
        # coset r_v takes exactly one parabolic simple root to alpha_s.
        if u == v:
            assert roots[v].count(unit[s])==1
            fix.append((a,b)[roots[v].index(unit[s])])
        else:
            assert u<0 or abs(L[u]-L[v])==1
            fix.append(e)
    step.append(row)
    corr.append(fix)

N = len(wt)
down, ideal = [], []
up = [0]*N
for v in range(N):
    ds = []
    if v:
        p,s = par[v]
        ds = [(p,e)] + [(step[u][s],mul(corr[u][s],k)) for u,k in down[p]]
    assert len({u for u,k in ds}) == L[v]
    assert all(0<=u<v and L[u]+len(dw[k])<=L[v]-1 for u,k in ds)
    down.append(ds)
    B = 1<<v
    for u,k in ds:
        up[u] |= 1<<v
        if L[u]+1 == L[v]:
            B |= ideal[u]
    if v:
        # Projecting all subwords of s*r_p*w0 gives an independent ideal.
        Q = ideal[p]
        for u in bits(ideal[p]):
            Q |= 1<<step[u][s]
        assert Q==B
    ideal.append(B)
print("ab cosets built:",N,"seconds:",round(monotonic()-start,2),flush=True)

def edge_info(x,y):
    i,k = next((i,k) for i,(u,k) in enumerate(down[y],1) if u==x)
    return i,k
def describe(x,w,z,q,P):
    def maxword(v): return word[v]+dw[long]
    def image(y):
        i,k = edge_info(x,y)
        return (word[y]+dw[lift[k]], L[y]+len(dw[lift[k]]),
                L[w]+6+q[y], retain[k], maxword(y), i)
    U = list(bits(up[x]&ideal[w]))
    assert (ideal[z]>>x)&1 and (ideal[w]>>z)&1
    return dict(x=maxword(x),w=maxword(w),top_length=L[w]+6,
                bottom_degree=L[w]+6+q[x],witness=maxword(z),
                witness_degree=L[w]+6+q[z],
                positive_images=[image(y) for y in P],
                all_literal_maximal_images=[image(y) for y in U
                                           if edge_info(x,y)[1]==e])

pairs = zero = need = fails = ordinary_misses = 0
profiles, edges = Counter(), Counter()
samples = {}
for h,layer in enumerate(layers):
    for w in layer:
        B = ideal[w]
        # Exactly 6 internal reflections; L[u] strictly lower cosets.
        # All other reflections are counted once by the deletion at
        # the upper minimal rep. Thus d_w(r_u*w0) = 6 + L[u] + #up.
        q = {u:L[u]+(up[u]&B).bit_count()-h for u in bits(B)}
        assert min(q.values())>=0 and q[w]==0
        pairs += len(q)
        pos = closure = 0
        for u,f in q.items():
            if f:
                pos |= 1<<u
                closure |= ideal[u]
        zero += len(q)-pos.bit_count()
        for x in bits(closure & ~pos):
            need += 1
            P = list(bits(up[x]&pos))
            masks = [retain[edge_info(x,y)[1]] for y in P]
            profile = tuple(sorted(set(masks)))
            profiles[profile] += 1
            edges.update(masks)
            ordinary_misses += int(not P)
            fails += int("ab" not in profile)
            if profile not in samples:
                z = next(z for z in bits(pos) if (ideal[z]>>x)&1)
                samples[profile] = describe(x,w,z,q,P)
                print("first retention profile",profile,samples[profile],flush=True)
    if h+6 in (10,12,14,16,18,20,22,24,26,28,30,32):
        print("max top length",h+6,"tops",sum(map(len,layers[:h+1])),
              "pairs",pairs,"zero",zero,"need",need,"fail",fails,
              "no ordinary detector",ordinary_misses,
              "profiles",dict(profiles),"edge retention",dict(edges),
              "seconds",round(monotonic()-start,2),flush=True)
    if h+6 in (10,12,14):
        assert (pairs,zero,need)=={10:(25,23,0),12:(94,73,0),14:(310,211,0)}[h+6]
```
