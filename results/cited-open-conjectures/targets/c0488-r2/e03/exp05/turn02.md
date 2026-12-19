```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from math import comb, prod
import random

# F4 = F2[w]/(w^2+w+1), w encoded as 2.
M = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
def norm(x):
    a = next(v for v in x if v)
    return tuple(M[M[a][a]][v] for v in x)

P = sorted({norm(x) for x in product(range(4), repeat=4)
            if sum(v != 0 for v in x) in (2,4)})
assert len(P) == 45
def tangent(x,y):
    a = 0
    for s,t in zip(x,y):
        a ^= M[M[s][s]][t]
    return a == 0
def mask(I):
    return sum(1 << i for i in I)
planes = [mask(i for i,y in enumerate(P) if tangent(x,y)) for x in P]
lines = set()
for i,j in combinations(range(45),2):
    if tangent(P[i],P[j]):
        pts = [j] + [P.index(norm(tuple(a ^ M[t][b] for a,b in zip(P[i],P[j]))))
                     for t in range(4)]
        lines.add(mask(pts))
assert len(lines) == 27 and all(h.bit_count() == 13 for h in planes)
assert all(sum((h >> i) & 1 for h in planes) == 13 for i in range(45))

# Exact cubic and quadratic evaluation rows, using two binary bitplanes.
def rows(d):
    mons = list(combinations_with_replacement(range(4),d))
    out = []
    for x in P:
        lo = hi = 0
        for j,mon in enumerate(mons):
            v = 1
            for i in mon:
                v = M[v][x[i]]
            lo |= (v & 1) << j
            hi |= (v >> 1) << j
        out.append(lo | (hi << len(mons)))
    return out
Q,C = rows(2),rows(3)
def reduce_row(v,B,w):
    for bit,u1,u2,u3 in B:
        s = bool(v & bit) + 2*bool(v & (bit << w))
        if s:
            v ^= (u1,u2,u3)[s-1]
    return v
def append_reduced(B,v,w):
    if not v:
        return B
    hi,lo = divmod(v,1 << w)
    nz = lo | hi
    bit = nz & -nz
    wv = hi | ((lo ^ hi) << w)
    vals = (0,v,wv,v^wv)
    s = bool(lo & bit) + 2*bool(hi & bit)
    return B + ((bit,*(vals[M[M[s][s]][j]] for j in (1,2,3))),)
def basis(inds,arr,w):
    B = ()
    for i in inds:
        B = append_reduced(B,reduce_row(arr[i],B,w),w)
    return B
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

# Choose a tangent plane having MAXIMUM occupancy c. Averaging gives
# c >= ceil(22*13/45) = 7; all tangent planes are unitarily equivalent.
# Check transitivity directly with coordinate permutations, diagonal
# scalings, and one unitary transvection interchanging point supports.
from itertools import permutations
def trans(x,y):
    a = 0
    for s,t in zip(x,y):
        a ^= M[s][M[t][t]]
    return norm(tuple(s ^ M[a][t] for s,t in zip(x,y)))
start = P[0]
orbit = {norm(tuple(M[a][start[j]] for a,j in zip(s,perm)))
         for s in product((1,2,3),repeat=4) for perm in permutations(range(4))}
orbit |= {trans(x,y) for x in list(orbit) for y in P}
assert len(orbit) == 45

H = planes[0]
inside = list(bits(H))
outside = list(bits(((1 << 45)-1) ^ H))
random.Random(771).shuffle(outside)
inlines = [l for l in lines if l & H == l]
assert len(inlines) == 3 and len(outside) == 32
ins = {}
for c in range(7,14):
    group = []
    for I in combinations(inside,c):
        a = mask(I)
        if not any(a & l == l for l in inlines):
            group.append((a,len(basis(I,C,20))))
    if group:
        ins[c] = group
print("c : cubic rank distribution inside the maximum tangent plane",
      {c:dict(sorted(Counter(r for _,r in g).items())) for c,g in ins.items()},
      flush=True)

# H_Y(3) >= H_{Y in H}(3) + H_{Y outside H}(2): multiply the
# quadrics by the plane equation to get the second summand.
# Split the 32 outside points into halves. Enumerate the more populated
# half first; when its quadratic rank reaches cap, only closure rows
# may be used. This never prunes a qualifying Y.
def outside_candidates(n,cap,c):
    found = {}
    for direction in (0,1):
        left,right = ((outside[:16],outside[16:]) if direction == 0
                      else (outside[16:],outside[:16]))
        least = (n+1)//2 if direction == 0 else n//2+1
        def emit(a,B):
            if all((a & h).bit_count() <= c for h in planes):
                found[a] = len(B)
        def right_dfs(j,need,a,B):
            if need == 0:
                emit(a,B)
                return
            if len(B) == cap:
                avail = [i for i in right[j:] if not reduce_row(Q[i],B,10)]
                for t in combinations(avail,need):
                    emit(a | mask(t),B)
                return
            for s in range(j,17-need):
                i = right[s]
                T = append_reduced(B,reduce_row(Q[i],B,10),10)
                right_dfs(s+1,need-1,a | (1 << i),T)
        def left_dfs(j,t,a,B):
            if t >= least:
                right_dfs(0,n-t,a,B)
            if t == n or t+16-j < least:
                return
            for s in range(j,16):
                if t+16-s < least:
                    break
                i = left[s]
                v = reduce_row(Q[i],B,10)
                if v and len(B) == cap:
                    continue
                left_dfs(s+1,t+1,a | (1 << i),append_reduced(B,v,10))
        left_dfs(0,0,0,())
    return found

for c,g in ins.items():
    cap = 14-min(r for _,r in g)
    outs = outside_candidates(22-c,cap,c)
    print("c",c,"outside size",22-c,"cap",cap,
          "outside survivors by quadratic rank",dict(Counter(outs.values())),flush=True)
    tested = hits = 0
    witness = None
    for b,r2 in outs.items():
        for a,r3 in g:
            if r2+r3 > 14:
                continue
            y = a | b
            if any(y & l == l for l in lines):
                continue
            if any((y & h).bit_count() > c for h in planes):
                continue
            tested += 1
            r = len(basis(bits(y),C,20))
            if r <= 14:
                hits += 1
                witness = (r,[P[i] for i in bits(y)])
    print("full cubic rank tests",tested,"hits",hits,"last witness",witness,flush=True)

# Independent obstruction for *any* accepted host, including nonrational
# cut points: test the Hilbert-function bounds for two successive links.
def HF(degs,t):
    return sum((-1)**len(J)*comb(3+t-sum(J),3)
               for s in range(4) for J in combinations(degs,s) if sum(J)<=t)
n,h,d = 22,14,3
for degs in [(3,3,4),(2,3,4)]:
    t = sum(v-1 for v in degs)-d-1
    nc,hc = prod(degs)-n,HF(degs,t)-n+h
    print("CI degrees, CI Hilbert value, residual length, residual rank cap, degree:",
          degs,HF(degs,t),nc,hc,t)
    n,h,d = nc,hc,t
```
