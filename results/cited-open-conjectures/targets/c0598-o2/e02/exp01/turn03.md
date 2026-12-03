```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
import numpy as np

V = range(20)
U = (1 << 20) - 1
def rot(v):
    s,n = (0,6) if v < 6 else (6,2) if v < 8 else (8,6) if v < 14 else (14,6)
    return s + (v-s+1) % n

def orbit(e):
    out = set()
    while e not in out:
        out.add(e)
        e = tuple(sorted(map(rot,e)))
    return sorted(out)

groups = [orbit(e) for e in combinations(range(6,20),2) if e == min(orbit(e))]
def graph(b,c,m):
    a = [0]*20
    def link(u,v):
        a[u] |= 1<<v
        a[v] |= 1<<u
    for i in range(6):
        link(i,(i+1)%6)
    for s,n,S in [(6,2,(0,2,4)),(8,6,{"F":(0,1,3),"2":(1,3),"3":(0,3)}[b]),
                  (14,6,{"F":(0,1,4),"2":(0,4),"3":(1,4)}[c])]:
        for j in range(n):
            for d in S:
                link(s+j,(j+d)%6)
    for i,g in enumerate(groups):
        if m >> i & 1:
            for u,v in g:
                link(u,v)
    return a

def closure(a,t):
    z = 0
    for v in t:
        z |= a[v] | (1<<v)
    return z

# Give a short certificate for the untrimmed construction:
# use only edge orbits that must be present in any P6-free filling.
a = graph("F","F",0)
forced = []
for i,g in enumerate(groups):
    u,v = g[0]
    for S in combinations(range(6),4):
        witness = next((p for p in permutations((*S,u,v))
                        if all(bool(a[p[h]] >> p[j] & 1) == (j == h+1)
                               for h,j in combinations(range(6),2))),None)
        if witness:
            forced.append((i,witness))
            break
print("FF forced-present edge representatives and paths if absent:",
      [(groups[i][0],p) for i,p in forced])

# Minimize the number of forced orbits needed for a dominating triple.
for size in range(len(forced)+1):
    best = None
    for subset in combinations(forced,size):
        g = graph("F","F",sum(1<<i for i,p in subset))
        t = next((t for t in combinations(V,3) if closure(g,t) == U),None)
        if t:
            best = ([(groups[i][0],p) for i,p in subset],t)
            break
    if best:
        print("FF domination certificate (forced edges with paths, then triple):",best)
        break

masks = {
    "23":[4642,4643,21026,70178,70179],
    "32":[21008,21009,21040,21136,21137],
    "33":[0,1,128,129,1024,1025,1152,1153,6912,6944,7040,8192,8193,8320,8321,
          9216,9217,9344,9345,18976,20000,20768,23296,23328,23424,28960,51552,
          51680,52064,53856,53984,54112,55648,55904,65536,65537,65664,65665,
          66560,66561,66688,66689,72448,72480,72576,73728,73729,73856,73857,
          74752,74753,74880,74881,117088,117216,119392,119520]}
six = [(s,sum(1<<v for v in s)) for s in combinations(V,6)]
def induced_p6(a,s,z):
    deg = sorted((a[v]&z).bit_count() for v in s)
    if deg != [1,1,2,2,2,2]:
        return False
    seen = 1<<s[0]
    while True:
        grow = seen
        for v in s:
            if seen >> v & 1:
                grow |= a[v]&z
        if grow == seen:
            return seen == z
        seen = grow

def pair_kernel(cl):
    dest = [[v for v in V if z >> v & 1] for z in cl]
    clarr = np.array(cl,dtype=np.uint32)
    R = np.uint32(U) ^ (clarr[:,None] | clarr[None,:])
    while True:
        # Q[D] contains precisely the current robber vertices that can
        # reach R[D] by passing or taking a single edge.
        Q = np.zeros_like(R)
        for v in V:
            Q |= np.where((R >> v) & 1, clarr[v], np.uint32(0))
        Q = np.stack([np.bitwise_and.reduce(Q[d,:],axis=0) for d in dest])
        Q = np.stack([np.bitwise_and.reduce(Q[:,d],axis=1) for d in dest],axis=1)
        Q &= R
        if np.array_equal(Q,R):
            return R
        R = Q

sharp = []
total_paths = 0
two_turn = 0
for variant,ms in masks.items():
    for m in ms:
        a = graph(*variant,m)
        total_paths += sum(induced_p6(a,s,z) for s,z in six)
        cl = [a[v] | (1<<v) for v in V]
        # Check the two-turn strategy directly, including robber passes.
        responses = {tuple(sorted((u,v,w))) for u in V if cl[0] >> u & 1
                     for v in V if cl[0] >> v & 1 for w in V if cl[1] >> w & 1}
        start = closure(a,(0,0,1))
        assert all(start >> r & 1 or any(cl[r] & ~closure(a,D) == 0 for D in responses)
                   for r in V)
        two_turn += 1
        R = pair_kernel(cl)
        sizes = [int(R[t]).bit_count() for t in combinations_with_replacement(V,2)]
        if min(sizes):
            sharp.append((sum(x.bit_count() for x in a)//2,variant,m,
                          [(groups[i][0]) for i in range(17) if m >> i & 1],
                          min(sizes),max(sizes),sum(sizes)))
print("Independent check: six-subsets tested, induced P6s, two-turn wins:",
      sum(map(len,masks.values()))*len(six),total_paths,two_turn)
print("Tight masks:",[(v,m) for _,v,m,*_ in sharp])
print("Sparsest tight example (edges,variant,mask,edge reps,min/max/sum safe starts for 210 pairs):",
      min(sharp))
```
