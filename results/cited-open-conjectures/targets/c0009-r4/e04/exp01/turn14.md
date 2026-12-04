```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import comb
import numpy as np

# Can the forced high--high blue anchor edge always be chosen with
# more than ten common blue neighbors? This is a selection test:
# it does NOT claim an individual low-codegree branch is UNSAT.
N = 40
D = (25, 26, 27)
shape = (41,)*3
coords = np.indices(shape, dtype=np.int32)
size = coords.sum(axis=0)
valid = size <= N
degree_sum = sum(d*x for d,x in zip(D,coords))

def blue_floor(s):
    if s <= 0:
        return 0
    q,r = divmod(s,9)
    turan = (9-r)*q*(q-1)//2 + r*q*(q+1)//2
    return max(turan, comb(max(1,s-8),2))

B = np.array([blue_floor(s) for s in range(41)], dtype=np.int32)
assert all(B[i+2]-B[i+1] >= B[i+1]-B[i] for i in range(39))

def prefix_max(x):
    for axis in range(3):
        x = np.maximum.accumulate(x,axis=axis)
    return x

def hereditary(ok):
    for axis in range(3):
        ok = np.logical_and.accumulate(ok,axis=axis)
    return ok

def after(a, types):
    # Evaluate a at x minus one occurrence of each given type;
    # value zero if the indicated vertices cannot be selected.
    shift = Counter(types)
    cuts = tuple(slice(shift[i],None) for i in range(3))
    src = tuple(slice(None,-shift[i] or None) for i in range(3))
    out = np.zeros_like(a)
    out[cuts] = a[src]
    return out

pairs = list(combinations_with_replacement(range(3),2))
def key(U,*more):
    return tuple(sorted((*U,*more)))

def pair_cap(i,j,k):
    return k if isinstance(k,int) else k[i,j]

def common_cap(U,k):
    # U is a blue clique of high vertices; its red neighborhoods
    # are outside U. For two blue high vertices of degrees d,e,
    # their RED codegree equals their BLUE codegree + 40-d-e.
    # Bonferroni thus upper-bounds the number seeing all of U blue.
    if len(U)>=5:
        return -1
    if not U:
        return N
    top = min(N-len(U),*(D[i] for i in U))
    for h in range(2,len(U)+1):
        for sub in combinations(U,h):
            intersection_bounds = [
                pair_cap(i,j,k)+40-D[i]-D[j] for i,j in combinations(sub,2)]
            if min(intersection_bounds)<0:
                return -1
            ub = 40-h-sum(39-D[i] for i in sub)+sum(intersection_bounds)
            # Other vertices of this pinned clique already see the subclique.
            top = min(top,ub-(len(U)-h))
    return top

def sieve(k):
    # X is ANY high-vertex subset in the common blue neighborhood of U.
    # The array records necessary conditions on X's three degree counts.
    # An empty U gives the high graph; the minimum-blue-edge bound uses
    # the inherited linear order, not an assumed ordering of degree types.
    card = {}
    part = {}
    final = None
    for h in reversed(range(5)):
        for U in combinations_with_replacement(range(3),h):
            cap = common_cap(U,k)
            ok = valid & (size<=cap)
            if h==4:
                # A fifth vertex adjacent to the four gives a blue K5.
                ok &= size==0
            elif cap>=0:
                vertex_upper = []
                side_upper = []
                for i in range(3):
                    nxt = key(U,i)
                    v = after(card[nxt],(i,))
                    vertex_upper.append(v)
                    side_upper.append([after(part[nxt][j],(i,)) for j in range(3)])
                    # There are only 39-d_i possible red neighbors anywhere.
                    ok &= (coords[i]==0) | (v>=size-1-(39-D[i]))
                    if common_cap(nxt,k)<0:
                        ok &= coords[i]==0
                edge_hi = {}
                for i,j in pairs:
                    if i==j:
                        edge_hi[i,j] = coords[i]*side_upper[i][j]//2
                    else:
                        edge_hi[i,j] = np.minimum(coords[i]*side_upper[i][j],
                                                  coords[j]*side_upper[j][i])
                max_edges = np.minimum(sum(edge_hi.values()),
                                       sum(coords[i]*vertex_upper[i] for i in range(3))//2)
                min_edges = B[np.minimum(size,40)]
                ok &= max_edges>=min_edges

                if h<=2:
                    # Each triangle is counted once per edge by codegrees
                    # and once per vertex by e(its neighborhood).
                    tri_hi = np.zeros(shape,np.int32)
                    max_pair = np.zeros(shape,np.int32)
                    for i,j in pairs:
                        z = after(card[key(U,i,j)],(i,j))
                        tri_hi += edge_hi[i,j]*z
                        max_pair = np.maximum(max_pair,np.where(edge_hi[i,j]>0,z,0))
                    def triangle_ok(m):
                        den = np.maximum(1,size)
                        lo = np.minimum(39,2*m//den)
                        rem = 2*m - den*lo
                        lower = den*B[lo] + rem*(B[lo+1]-B[lo])
                        return (lower<=tri_hi) & (lower<=max_edges*max_pair)
                    ok &= triangle_ok(min_edges)
                if h==0:
                    root_hi = max_edges.copy()
                    root_tri = triangle_ok
            ok = hereditary(ok)
            # If no vertex of this clique can exist, zero remains a
            # harmless upper bound for a candidate's number of neighbors.
            card[U] = prefix_max(np.where(ok,size,0))
            part[U] = [prefix_max(np.where(ok,x,0)) for x in coords]
            if h==0:
                low = np.maximum(0,40-size)
                # For the FULL high set, every other vertex has degree <=24.
                # Subtract at least twice e(low) from low degree capacity.
                cross_hi = np.minimum(low*size,24*low-2*B[np.minimum(low,40)])
                full_lo = np.maximum(B[np.minimum(size,40)],(degree_sum-cross_hi+1)//2)
                final = ok & (degree_sum+24*low>=992) & (root_hi>=full_lo)
                final &= root_tri(full_lo)
    return [tuple(map(int,x)) for x in np.argwhere(final)]

for v in (10,11,12,13,14):
    left = sieve(v)
    print("Assumed cap on EVERY high-high blue codegree",v,
          "surviving exact degree-profile relaxation",len(left),
          "high-set sizes",sorted(Counter(map(sum,left)).items()),
          "first profiles (#25,#26,#27)",left[:10],flush=True)

# Independent small arithmetic certificate for the cap-11 selection
# result. No triangle of high vertices is possible: even the three
# smallest degrees yield red-neighborhood union >=39 outside a triple
# with only 37 available slots. Consequently high-blue degrees <=9,
# and the peeling bound puts the whole high set at size <=22.
assert min(sum(D[i] for i in U)-36 for U in combinations_with_replacement(range(3),3)) == 39
triangle_free_sizes = [h for h in range(41) if 2*blue_floor(h)<=9*h]
assert max(triangle_free_sizes)==22
profiles = []
for x in range(41):
    for y in range(41-x):
        for z in range(41-x-y):
            h=x+y+z
            if h>22 or x+2*y+3*z<32:
                continue
            # Vertices of degrees 26 and 27 are mutually red (blue
            # codegree would be >=12), hence they total at most nine.
            if y+z>9: continue
            # A degree-27 vertex cannot see even a degree-25 vertex
            # blue under cap 11. It has only twelve red neighbors.
            if z and h>13: continue
            profiles.append((x,y,z))
assert profiles==[]
print("Independent cap-11 arithmetic check: surviving profiles",profiles,
      "; some forced anchor edge always has c>=12.",flush=True)

inventory=Counter()
for u,v in combinations(range(40),2):
    if u+v>39: continue
    for p in range(min(18,v-u-1)+1):
        for q in range(min(18,39-v+u)+1):
            if 10<=p+q<=18 and (p*q==0 or max(p,q)<=9):
                inventory[p+q]+=1
print("Absolute-order reflection-reduced branch inventory by c:",
      sorted(inventory.items()),"can omit by selecting c>=12",
      inventory[10]+inventory[11],"remaining",sum(inventory.values())-inventory[10]-inventory[11],
      "before individual UNSAT exclusions",flush=True)
```
