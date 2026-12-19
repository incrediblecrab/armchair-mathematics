```python
import itertools as it
import os
import pickle
import tempfile
from collections import Counter

import numpy as np

# Index A by the seven high columns and B by the seven high rows. For any
# legal pairing these labels also index the paired low rows and low columns.
# The formerly fixed low-to-low matching now has arbitrary endpoints A -> B.
F = [(0,0),(1,0),(1,1),(2,2),(3,2),(3,3),(4,4),(5,4),(6,5),(6,6)]
full = 127
subs = np.arange(128, dtype=np.int16)
pc = np.array([x.bit_count() for x in range(128)], dtype=np.int16)
triples = [x for x in range(128) if x.bit_count() == 3]
mid = {x:i for i,x in enumerate(triples)}
parts = [(t,z,127 ^ (t|z)) for z in range(128) if z.bit_count() <= 2
         for t in range(128) if not t & z]
P = np.array(parts, dtype=np.int16)
def unions(rows):
    a = [0]*128
    for j,r in enumerate(rows):
        for x in range(1<<j):
            a[(1<<j)|x] = a[x]|r
    return np.array(a, dtype=np.int16)

def local(finc):
    # Local orientation: A as given, B reversed. In both, outgoing cross
    # arcs are a matching, and finc[v] describes incoming cross neighbors.
    dcol = [4-x.bit_count() for x in finc]
    matched_counts = pc[subs[None,:] & np.array(triples)[:,None]]
    required = 3*pc[subs][None,:] - matched_counts
    crossin = pc[unions(finc)]
    result = np.empty((35,len(parts)),dtype=bool)
    for i,(t,z,w) in enumerate(parts):
        allowed = [(127 ^ (1<<v)) & (~w if (t>>v)&1 else 127) for v in range(7)]
        inc = [sum(1<<v for v in range(7) if allowed[v]>>j&1) for j in range(7)]
        # Necessary expansion of every one-class subset AFTER identifying
        # its paired diagonals. Use all still-allowed internal arcs.
        availout = pc[unions(allowed) & (127 ^ subs)]
        availin = pc[unions(inc) & (127 ^ subs)]
        if np.any((availin+crossin)[1:] < 3):
            result[:,i] = False
            continue
        expandable = np.all((availout[None,:]+matched_counts)[:,1:] >= 3,axis=1)
        # Exact bipartite b-matching feasibility for internal degrees:
        # max-flow/min-cut inequalities for all subsets of rows.
        cap = sum(np.minimum(dcol[j], pc[subs & inc[j]]) for j in range(7))
        result[:,i] = expandable & np.all(required <= cap,axis=1)
    return result

okA = local([sum(1<<b for b,c in F if c==a) for a in range(7)])
okB = local([sum(1<<a for d,a in F if d==b) for b in range(7)])
# Here part A has t=U_A, w=W_A; part B has t=W_B, w=U_B.
ii,jj = np.where(pc[P[:,1]][:,None] + pc[P[:,1]][None,:] == 2)
good = okA.any(axis=0)[ii] & okB.any(axis=0)[jj]
ii,jj = ii[good],jj[good]
heavy = np.zeros(len(ii),dtype=np.int16)
for e,(b,a) in enumerate(F):
    crosses = ((P[ii,2] >> a)&1) & ((P[jj,2] >> b)&1)
    heavy |= crosses << e
keep = (heavy != 0) & ((heavy & (heavy-1)) == 0)
ii,jj,heavy = ii[keep],jj[keep],heavy[keep]
U = P[ii,0] | (P[jj,2] << 7)
W = P[ii,2] | (P[jj,0] << 7)
print("potential sole-heavy-crossing partitions before fixing the matching:",len(ii),flush=True)

# The eight following relabelings preserve the whole prescribed heavy forest.
autos = []
for exchange,flipA,flipB in it.product(range(2),repeat=3):
    a,b = list(range(7)),list(range(7))
    if exchange:
        a[:4]=b[:4]=[2,3,0,1]
    if flipA:
        a[5],a[6]=6,5
    if flipB:
        b[4],b[5]=5,4
    assert {(b[x],a[y]) for x,y in F} == set(F)
    autos.append((a,b))

def orbit(m):
    return {tuple(sorted((a[x],b[y]) for x,y in m)) for a,b in autos}

byraw,byac = Counter(),Counter()
orbitcount = 0
survivors = []
seen = set()
adj = [(e,f,0 if F[e][1]==F[f][1] else 1)
       for e in range(10) for f in range(10) if e!=f and
       (F[e][1]==F[f][1] or F[e][0]==F[f][0])]
for am in triples:
    AA = [x for x in range(7) if am>>x & 1]
    for bm in triples:
        BB = [x for x in range(7) if bm>>x & 1]
        js = np.flatnonzero(okA[mid[am],ii] & okB[mid[bm],jj])
        for perm in it.permutations(BB):
            m = tuple(zip(AA,perm))
            if m in seen:
                continue
            o = orbit(m)
            seen.update(o)
            orbitcount += 1
            keep = np.ones(len(js),dtype=bool)
            for x,y in m:
                keep &= ((U[js] & (1<<x)) == 0) | ((W[js] & (128<<y)) == 0)
            js2 = js[keep]
            dom = []
            for e in range(10):
                jj2 = js2[heavy[js2] == (1<<e)]
                dom.append(list(zip(U[jj2].tolist(), W[jj2].tolist())))
            nraw = sum(bool(d) for d in dom)
            byraw[nraw] += len(o)
            if nraw < 10:
                continue
            changed = True
            while changed and all(dom):
                changed = False
                for e,f,side in adj:
                    before = dom[e]
                    other = set(d[side] for d in dom[f])
                    valid = {s for s in set(d[side] for d in before)
                             if any(not (s & q) for q in other)}
                    dom[e] = [d for d in before if d[side] in valid]
                    changed |= len(dom[e]) != len(before)
                    if not dom[e]:
                        break
            byac[bool(all(dom))] += len(o)
            if all(dom):
                survivors.append((m,len(o),dom))

assert len(seen)==7350 and sum(byraw.values())==7350
print("matching placements:",len(seen),"orbits:",orbitcount)
print("placements by number of heavy edges individually admitting a cut:",sorted(byraw.items()))
print("among placements with all ten, survive shared-end disjointness propagation:",dict(byac))
print("surviving orbits:",len(survivors))
if survivors:
    sizes = [sum(map(len,d)) for _,_,d in survivors]
    print("surviving total domains per orbit, min/median/max:",
          min(sizes),sorted(sizes)[len(sizes)//2],max(sizes))
    with tempfile.NamedTemporaryFile(prefix="path14-domains-",suffix=".pickle",delete=False) as fp:
        pickle.dump((F,survivors),fp)
        print("domain archive:",fp.name)
```

