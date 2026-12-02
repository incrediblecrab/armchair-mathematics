```python
from itertools import product, combinations_with_replacement
from collections import Counter
import numpy as np

# Exhaust all rank-two perturbations at r=7, not just V=U.
r = 7
D = 2*r + 1
F = np.array(list(product(range(3), repeat=2)), dtype=np.int16)
J = np.array(list(product(range(3), repeat=r)), dtype=np.int16)
q = len(J)
powers = 3**np.arange(r-1, -1, -1)
neg = ((-J) % 3) @ powers
add = np.zeros((q, q), dtype=np.int16)
L = np.zeros((q, q), dtype=np.uint8)
for i, p in enumerate(powers):
    a = J[:, i, None]
    b = J[None, :, i]
    add += ((a+b) % 3)*p
    L += (a + (a-b) % 3).astype(np.uint8)
# L[j,h] = sum_i (j_i + [j_i-h_i]_3), before adding the marker.
layers = [L == D, L == D-1]
del L

perms = []
for m in product(range(3), repeat=4):
    a,b,c,d = m
    if (a*d-b*c) % 3:
        P = F @ np.array(m).reshape(2,2) % 3
        perms.append(tuple(3*P[:,0] + P[:,1]))

def indexed_certificate(U,V,w):
    t = J @ V % 3
    out = []
    for eps in (0,1):
        x = (J - t @ U.T - eps*w) % 3
        ok = (x+J).sum(axis=1) == D-eps
        exps = ((x==1).sum(axis=1) + (J==1).sum(axis=1))[ok]
        out.append(sum(1 << int(z) for z in exps))
    return out

seen = set()
stats = Counter()
for rows in combinations_with_replacement(range(9),r):
    if rows in seen:
        continue
    orbit = {tuple(sorted(p[i] for i in rows)) for p in perms}
    seen.update(orbit)
    V = F[list(rows)]
    if not any((V[i,0]*V[j,1]-V[i,1]*V[j,0]) % 3
               for i in range(r) for j in range(i)):
        continue
    stats["rank_two_V_orbits"] += 1
    stats["rank_two_V_multisets"] += len(orbit)
    JV = J @ V % 3
    tid = 3*JV[:,0] + JV[:,1]
    # fail[eps][t,h] iff no j of checksum t gives the target with shift h.
    fail = [np.array([~layer[tid==s].any(axis=0) for s in range(9)])
            for layer in layers]
    f,g = fail
    if not g.all(axis=0).size:
        raise AssertionError
    if np.any(~g.any(axis=1)):
        stats["V_orbits_repaired_by_one_marked_checksum_for_every_shift"] += 1
        continue
    W0 = np.flatnonzero(g[0])
    A = np.flatnonzero(f[3] & f[6,neg])
    B = np.flatnonzero(f[1] & f[2,neg])
    for a in A:
        if a == 0:
            continue
        plus, minus = add[a,B], add[a,neg[B]]
        keep = ((B!=0) & (B!=a) & (B!=neg[a]) &
                f[4,plus] & f[8,neg[plus]] & f[5,minus] & f[7,neg[minus]])
        bs = B[keep]
        m00,m10 = JV[a]
        m01,m11 = JV[bs].T
        # I-M invertible gives invertible B_basis; I+M singular is
        # necessary for a failed automatic repair. M = V^T U.
        bs = bs[(((1-m00)*(1-m11)-m10*m01) % 3 != 0) &
                (((1+m00)*(1+m11)-m10*m01) % 3 == 0)]
        stats["remaining_U_with_no_unmarked_repair"] += len(bs)
        if not len(bs):
            continue
        wa = W0[g[3,add[a,W0]] & g[6,add[neg[a],W0]]]
        if not len(wa):
            continue
        for b in bs:
            wb = wa[g[1,add[b,wa]] & g[2,add[neg[b],wa]]]
            if not len(wb):
                continue
            U = np.column_stack((J[a],J[b]))
            image = {tuple(v) for v in (F @ (np.eye(2,dtype=int)+V.T@U).T) % 3}
            wb = np.array([w for w in wb if tuple(((1-J[w])@V)%3) not in image],
                          dtype=int)
            for s,h in ((4,add[a,b]), (8,neg[add[a,b]]),
                        (5,add[a,neg[b]]), (7,neg[add[a,neg[b]]])):
                wb = wb[g[s,add[h,wb]]]
            if len(wb):
                w = J[wb[0]]
                C = indexed_certificate(U,V,w)
                assert C == [0,0]
                print("COUNTEREXAMPLE r,D,|S| =",r,D,4*r+1,
                      "U =",U.tolist(),"V =",V.tolist(),"w =",w.tolist(),
                      "indexed unmarked,marked counts =",C,flush=True)
                raise SystemExit
print("Exhaustive r=7, arbitrary rank-two U,V and marker:", dict(stats))
print("counterexamples: 0")
```
