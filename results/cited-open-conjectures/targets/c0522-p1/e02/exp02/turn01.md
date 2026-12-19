```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from math import factorial, prod, comb
import numpy as np

# Vertex 4*a+i is (row i, label a). Type (i,j,d) has d=0 for
# equal labels and d=1 for unequal labels, including within a row.
R = range(4)
T = [(i,i,1) for i in R] + [(i,j,d) for i,j in combinations(R,2) for d in (0,1)]
tid = {t:i for i,t in enumerate(T)}
def edge_type(u,v):
    i,j = sorted((u%4,v%4))
    return tid[i,j,int(u//4 != v//4)]

typ = [[edge_type(u,v) if u != v else -1 for v in range(20)] for u in range(20)]
acts = [[tid[min(q[i],q[j]),max(q[i],q[j]),d] for i,j,d in T]
        for q in permutations(R)]
def image(g,q):
    return sum(((g >> i) & 1) << j for i,j in enumerate(q))

def spec(g):
    return {"clique_rows":[i for i in R if g >> i & 1],
            "row_pairs_01_02_03_12_13_23":
                [["none","equal","unequal","both"][(g >> (4+2*j)) & 3] for j in range(6)]}

def complement_diam_at_most_3(g):
    adj = [sum(1 << v for v,t in enumerate(ts) if t >= 0 and not (g >> t & 1))
           for ts in typ]
    for u in R:  # label 0 represents every label in this row
        reached = 1 << u
        for _ in range(3):
            old = reached
            while old:
                b = old & -old
                reached |= adj[b.bit_length()-1]
                old ^= b
        if reached != (1 << 20)-1:
            return False
    return True

# Sorted column masks encode the histogram without distinguishing identical columns.
hist = {d:[] for d in range(0,11,2)}
for h in combinations_with_replacement(range(16),5):
    d = sum(m.bit_count() for m in h)
    if d in hist:
        hist[d].append(h)
index = {d:{h:j for j,h in enumerate(hs)} for d,hs in hist.items()}
def vertices(h):
    return [4*a+i for a,m in enumerate(h) for i in R if m >> i & 1]
def reduced(h,u,v):
    z = list(h)
    z[u//4] ^= 1 << (u%4)
    z[v//4] ^= 1 << (v%4)
    return tuple(sorted(z))

child, partner = {}, {}
for d in range(2,11,2):
    child[d] = np.empty((len(hist[d]),d-1),np.int32)
    partner[d] = np.empty_like(child[d])
    for j,h in enumerate(hist[d]):
        u,*vs = vertices(h)
        for k,v in enumerate(vs):
            child[d][j,k] = index[d-2][reduced(h,u,v)]
            partner[d][j,k] = typ[u][v]

def matching_counts(on):
    p = np.ones(1,np.int32)
    for d in range(2,11,2):
        p = (p[child[d]] * on[partner[d]]).sum(axis=1,dtype=np.int32)
        if d == 8:
            p8 = p
    return p8,p

hs = hist[10]
opp = np.array([index[10][tuple(15-m for m in reversed(h))] for h in hs])
weight = np.array([120 // prod(factorial(n) for n in Counter(h).values()) for h in hs])
assert int(weight.sum()) == comb(20,10) and np.array_equal(opp[opp],np.arange(len(hs)))
assert np.all(matching_counts(np.ones(16,np.int32))[1] == 945)

# Test all 45 possible endpoint pairs in each canonical half, not just
# endpoint pairs involving the anchor used for the matching recurrence.
epos = list(combinations(range(10),2))
etype = np.empty((len(hs),45),np.int32)
eres = np.empty_like(etype)
for j,h in enumerate(hs):
    vs = vertices(h)
    for z,(s,t) in enumerate(epos):
        u,v = vs[s],vs[t]
        etype[j,z] = typ[u][v]
        eres[j,z] = index[8][reduced(h,u,v)]

stages = Counter()
labeled = Counter()
def count(stage,mult):
    stages[stage] += 1
    labeled[stage] += mult

seen = set()
dist = {b:Counter() for b in ("paired_bad","all_positive")}
best = {}
bad_sizes = Counter()
nearest_failure = None
INF = 10000

for g in range(1 << 16):
    if g in seen:
        continue
    orbit = {image(g,q) for q in acts}
    seen.update(orbit)
    mult = len(orbit)
    count("enumerated",mult)
    on = np.array([(g >> i) & 1 for i in range(16)],np.int32)
    degrees = [sum(int(on[t]) for t in typ[u] if t >= 0) for u in R]
    if min(degrees) < 12:
        continue
    count("degree",mult)
    if not complement_diam_at_most_3(g):
        continue
    count("diameter",mult)
    p8,p = matching_counts(on)
    good = p > 0
    assert np.any(good)
    fail = (~good) & good[opp]
    if np.any(fail):
        count("closure_failure",mult)
        f = int(weight[fail].sum())
        if nearest_failure is None or f < nearest_failure[0]:
            j = int(np.flatnonzero(fail)[0])
            nearest_failure = (f,g,hs[j],int(p[j]),int(p[opp[j]]))
        continue
    nb = int(weight[~good].sum())
    branch = "paired_bad" if nb else "all_positive"
    count(branch,mult)
    if nb:
        bad_sizes[nb] += 1

    # For a present edge this is the exact number of surviving perfect
    # matchings after its deletion. Only matchable opposite halves matter.
    margin = np.where(good[opp,None],p[:,None] - p8[eres],INF)
    mins = np.full(16,INF,np.int32)
    np.minimum.at(mins,etype.ravel(),margin.ravel())
    present = [i for i in range(16) if on[i]]
    assert all(0 <= mins[i] < INF for i in present)
    missing = [i for i in present if mins[i] > 0]
    stab = [q for q in acts if image(g,q) == g]
    nrow = len({min(q[i] for q in stab) for i in missing})
    gaps = (len(missing),nrow)
    dist[branch][gaps] += 1

    for metric,rank in (("label",gaps),("label_and_row",gaps[::-1])):
        key = branch,metric
        if key in best and (rank,g) >= best[key][0]:
            continue
        badidx = np.flatnonzero(~good)
        example = {
            "mask":g, "spec":spec(g), "row_degrees":degrees,
            "labeled_bad_halves":nb, "histogram_bad_halves":len(badidx),
            "example_bad_masks":hs[int(badidx[0])] if nb else None,
            "edge_types":len(present), "gaps_label_and_combined":gaps,
            "minimum_surviving_count_by_present_type":
                {T[i]:int(mins[i]) for i in present}
        }
        if not missing:
            cert = []
            for i in present:
                j,z = map(int,np.argwhere((etype == i) & (margin == 0))[0])
                vs = vertices(hs[j])
                u,v = (vs[k] for k in epos[z])
                cert.append((T[i],(u%4,u//4),(v%4,v//4),hs[j],
                             int(p[opp[j]]),int(p[j]),int(p8[eres[j,z]])))
            example["cert_type_uv_halfMasks_pOpp_pHalf_pReduced"] = cert
        best[key] = (rank,g),example

assert len(seen) == labeled["enumerated"] == 65536
print("half histogram count:",len(hs))
print("stage: (row-orbit representatives, labeled specifications)")
for s in ("enumerated","degree","diameter","closure_failure","all_positive","paired_bad"):
    print(s,stages[s],labeled[s])
print("nearest closure failure: (# oriented labeled failures, graph mask, half masks, pHalf, pOpp)",
      nearest_failure)
print("paired_bad: # labeled bad halves -> # graph representatives",sorted(bad_sizes.items()))
for b in ("paired_bad","all_positive"):
    print(b,"(unwitnessed S5 types, unwitnessed types after row stabilizer) -> # reps",
          sorted(dist[b].items()))
    if (b,"label") in best:
        print("best by S5:",best[b,"label"][1])
        if best[b,"label_and_row"][1]["mask"] != best[b,"label"][1]["mask"]:
            print("best by combined action:",best[b,"label_and_row"][1])
```
