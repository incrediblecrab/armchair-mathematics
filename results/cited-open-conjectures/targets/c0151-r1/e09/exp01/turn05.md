```python
import time
from collections import Counter
from fractions import Fraction
from itertools import combinations

import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Test arbitrary weights on the 12-cell core singled out in turn 2.
# At a violating maximum, on its occupied support, every weighted
# degree exceeds 9/16: differentiating gives (C_+^2)_ii = w_i s+(C),
# whereas (C_+^2)_ii <= (C^2)_ii = w_i (Bw)_i.
start = time.monotonic()
G = nx.from_graph6_bytes(br"KvZU\]t}a^Nf")
B0 = nx.to_numpy_array(G, dtype=np.int64)
h = len(G)
assert max(map(len, nx.find_cliques(G))) == 4
tri = [sum(1 << i for i in q) for q in combinations(range(h),3)
       if all(B0[i,j] for i,j in combinations(q,2))]
tf = [all(m&q != q for q in tri) for m in range(1<<h)]

def splits(m):
    a = m
    while True:
        if tf[a] and tf[m^a]:
            return True
        if not a:
            return False
        a = (a-1)&m

# Two triangle-free pieces suffice for all weights by clique budgets 2+2.
hard = [m for m in range(1, 1<<h) if not splits(m)]
hard.sort(key=lambda m: (m.bit_count(), m), reverse=True)
print("unsplit supports by size", dict(Counter(m.bit_count() for m in hard)),
      "of", (1<<h)-1, flush=True)

d = 64
scale = d**4
stats = Counter()
miss = []
worst = None
def check_support(mask):
    global worst
    S = [i for i in range(h) if mask >> i & 1]
    B = B0[np.ix_(S,S)]
    l = len(S)
    ix = np.triu_indices(l)
    p = len(ix[0])
    I = np.eye(l,dtype=np.int64)
    forms = []
    formkeys = set()
    def add(T):
        row = T[ix].copy()
        key = row.tobytes()
        if key not in formkeys:
            forms.append(row)
            formkeys.add(key)
    def rounded(Y):
        a,U = np.linalg.eigh((Y+Y.T)*.5)
        R = np.rint(d*U*np.sqrt(np.maximum(a,0))).astype(np.int64)
        assert np.max(np.abs(R)) < 10000
        H = d*d*B + R@R.T
        assert np.max(np.abs(H)) < 10**8
        add(16*H**2 - 9*scale)
    add((16*B - 9)*scale)
    a,U = np.linalg.eigh(B.astype(float))
    Y0 = (U*np.maximum(-a,0))@U.T
    rounded(Y0)
    for K in nx.find_cliques(nx.from_numpy_array(B)):
        if len(K) != 4:
            continue
        N = B[:,K]
        Y4 = N@(4*np.eye(4,dtype=np.int64)-1)@N.T
        add((16*(4*B+Y4)**2 - 9*16)*(scale//16))
        colors = np.argmin(N,axis=1)
        same = np.equal.outer(colors,colors)
        add(np.where(same, 5*B, B-1)*8*scale)

    lin = np.vstack((I,16*B-9))
    def products(rows):
        i,j = np.triu_indices(len(rows))
        return (rows[i[:,None],ix[0]]*rows[j[:,None],ix[1]]
                + rows[j[:,None],ix[0]]*rows[i[:,None],ix[1]])
    def improve(W):
        # At a pseudo-moment W, find a PSD Y with small weighted
        # residual. Floating point only proposes an integer Gram factor.
        Y = Y0.copy()
        Z = Y.copy()
        step = 1/max(W.flat)
        tau = 1.
        for it in range(100):
            H = Z - step*W*(B+Z)
            a,U = np.linalg.eigh(H)
            V = (U*np.maximum(a,0))@U.T
            nt = (1+np.sqrt(1+4*tau*tau))/2
            Z = V+(tau-1)/nt*(V-Y)
            tau,Y = nt,V
        rounded(Y)
    def solve(rows):
        global worst
        P = products(rows)
        P = P[np.any(P<0,axis=1)]
        for rep in range(9):
            ts = np.array(forms)
            k = len(ts)
            coeff = np.column_stack((ts.T/scale, P.T,-np.ones(p)))
            eq = np.r_[np.ones(k),np.zeros(len(P)+1)][None,:]
            result = linprog(np.r_[np.zeros(k+len(P)),1.], A_ub=coeff,
                             b_ub=np.zeros(p), A_eq=eq,b_eq=[1.],
                             bounds=[(0,None)]*(k+len(P))+[(-.125,None)],method="highs")
            assert result.success, result.message
            stats["LPs"] += 1
            if result.fun < -1e-8:
                # Each P denotes a product of two nonnegative linear
                # forms (symmetrized). A nonpositive entrywise sum proves
                # min_j w'T_j w <= 0. Verify without any LP tolerance.
                v = [max(0,round(float(x)*10**9)) for x in result.x[:-1]]
                b = sum(v[:k])
                assert b
                residual = np.array(v[:k],dtype=object) @ ts.astype(object)
                if len(P):
                    residual += scale*(np.array(v[k:],dtype=object) @ P.astype(object))
                r = Fraction(int(max(residual)), b*scale)
                if r <= 0:
                    worst = r if worst is None else max(worst,r)
                    stats["exact LP leaves"] += 1
                    return True, None
            mu = np.maximum(0,-result.ineqlin.marginals)
            if not mu.sum():
                return False,None
            W = np.zeros((l,l))
            W[ix] = mu/mu.sum()/2
            W += W.T.copy()
            old = len(forms)
            improve(W)
            if len(forms) == old or rep == 8:
                return False,W

    todo = [(lin,0)]
    visited = 0
    while todo and visited < 300 and time.monotonic()-start < 220:
        rows,depth = todo.pop()
        visited += 1
        ok,W = solve(rows)
        if ok:
            stats["depth"] = max(stats["depth"],depth)
            continue
        if W is None or depth >= 16:
            return False
        # Split on w_i >= c * sum(w). Choose a split that separates
        # both signs of a pseudo-moment row, instead of enumerating 12!.
        means = W.sum(axis=1)
        candidates = []
        for i in range(l):
            for c in set([max(1,min(63,round(64*means[i]))),
                          max(1,min(63,round(64*(W[i,i]/means[i] if means[i] else 0))))]):
                v = W[i] - (c/64)*means
                candidates.append((min(np.maximum(v,0).sum(),np.maximum(-v,0).sum()),i,c))
        merit,i,c = max(candidates)
        if merit < 1e-10:
            return False
        g = 64*I[i]-c
        todo.extend([(np.vstack((rows,g)),depth+1),(np.vstack((rows,-g)),depth+1)])
    return not todo

for i,m in enumerate(hard):
    if time.monotonic()-start >= 220:
        break
    if check_support(m):
        stats["proved size "+str(m.bit_count())] += 1
    else:
        miss.append(m)
    stats["supports attempted"] += 1
    if i in (0,9,49,149):
        print("progress",i+1,dict(stats),"seconds",round(time.monotonic()-start,1),flush=True)
print("core",repr(nx.to_graph6_bytes(G,header=False).strip()),"stats",dict(stats),
      "unresolved attempted",len(miss),"first masks",miss[:20],
      "unattempted",len(hard)-stats["supports attempted"],
      "largest exact normalized coefficient",str(worst),
      "seconds",round(time.monotonic()-start,1))
```
