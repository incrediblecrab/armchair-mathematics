```python
from collections import defaultdict
from functools import lru_cache
from time import monotonic
import numpy as np

start = monotonic()
B = 16
D = 1 << B
W = D // 4096
S = 1 << 28
FB = 50
F = 1 << FB

# Polynomials have integer coefficients in ascending degree order.
def mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i+j] += x*y
    return tuple(r)

def root_pair(pairs):
    p, q = (0, 1), (1,)
    for pc, qc in pairs:
        # Join the current root to the root of the next component.
        a = list(mul(p, pc))
        for i, x in enumerate(mul(q, qc)):
            a[i] -= x
        p, q = tuple(a), mul(q, pc)
    return p, q  # chi(tree), chi(tree minus root)

kids = [()]
size = [0]
pq = [None]
end = [0]

def forests(rem, lim, prefix):
    if rem == 0:
        yield tuple(prefix)
        return
    top = min(lim, end[min(rem, len(end)-1)])
    for i in range(top, 0, -1):
        prefix.append(i)
        yield from forests(rem-size[i], i, prefix)
        prefix.pop()

for n in range(1, 13):
    last = len(kids)-1
    for ch in forests(n-1, last, []):
        kids.append(ch)
        size.append(n)
        pq.append(root_pair(pq[i] for i in ch))
    end.append(len(kids)-1)

assert np.diff(end).tolist() == [1,1,2,4,9,20,48,115,286,719,1842,4766]

def scaled(p, bits):
    return tuple(c << (bits*j) for j, c in enumerate(reversed(p)))

def above(a, z):
    # Signs of the Taylor coefficients at z. Descartes is exact, with
    # multiplicities, since every root of this characteristic polynomial is real.
    a = list(a)
    changes = prev = 0
    while a:
        for i in range(1, len(a)):
            a[i] += z*a[i-1]
        v = a.pop()
        if v:
            sg = 1 if v > 0 else -1
            changes += (prev != 0 and prev != sg)
            prev = sg
    return changes

@lru_cache(None)
def ceiling(p, bits, rank):
    # Consecutive odd grid points bracket the eigenvalue strictly:
    # a nonintegral rational cannot be a root of a monic integer polynomial.
    den = 1 << bits
    a = scaled(p, bits)
    lo, hi = -4*den, 4*den
    while hi-lo > 1:
        m = (lo+hi)//2
        if above(a, 2*m+1) >= rank:
            lo = m
        else:
            hi = m
    return 2*hi+1

r1 = np.array([-16*D] + [ceiling(p, B, 1) for p,q in pq[1:]], dtype=np.int64)
r2 = np.array([-16*D] + [ceiling(p, B, 2) if len(p)>2 else -16*D
                          for p,q in pq[1:]], dtype=np.int64)
hs = np.unique(r1[1:])
row = np.searchsorted(hs, r1).astype(np.int32)
t_scaled = (hs + W)*(S//D)
s_scaled = (hs - W - 2)*(S//D)

polys = list(dict.fromkeys(p for pair in pq[1:] for p in pair))
pindex = {p:i for i,p in enumerate(polys)}
ids = [(pindex[p],pindex[q],int(r1[i])) for i,(p,q) in enumerate(pq[1:], 1)]
co = [scaled(p,B) for p in polys]

def value(a, z):
    v = 0
    for x in a:
        v = v*z+x
    return v

# At each probe cache each distinct scaled numerator/denominator once.
# Store directed integer roundings of the resulting exact rational responses
# for fast vectorized sums. A rounding ambiguity is never a rejection.
low = np.zeros((len(hs), len(kids)), dtype=np.int64)
upp = np.zeros_like(low)
for j, h0 in enumerate(hs):
    h = int(h0)
    vt = [value(a,h+W) for a in co]
    vs = [value(a,h-W-2) for a in co]
    st = [0]
    ss = [0]
    for ip, iq, hr in ids:
        if hr > h:
            st.append(0)
            ss.append(0)
            continue
        v = (S*D*vt[iq])//vt[ip]
        u = -((-S*D*vs[iq])//vs[ip])
        assert 0 <= v <= 4096*S and abs(u) < (1 << 56)
        st.append(v)
        ss.append(u)
    low[j] = st
    upp[j] = ss
print("rooted counts", np.diff(end).tolist(), "distinct H", len(hs),
      "cache seconds", round(monotonic()-start,1), flush=True)

surv = []
totals = []
for m in range(1,13):
    buckets = defaultdict(list)
    if m == 12:
        # The remaining forest is exactly the root's children in the other
        # order-12 half. Order the two half IDs to quotient the centroid swap.
        for u in range(end[11]+1,end[12]+1):
            ch = kids[u]
            buckets[len(ch)].append((u,ch))
    else:
        # Designate one largest branch, breaking size ties by largest ID.
        for ch in forests(23-m,end[m],[]):
            buckets[len(ch)].append((ch[0],ch))
    tested = schur = inertia = 0
    for entries in buckets.values():
        entries.sort(key=lambda a:a[0])
        keys = np.array([a for a,ch in entries],dtype=np.int32)
        A = np.ascontiguousarray(np.array([ch for a,ch in entries],
                                          dtype=np.int32).T)
        maxrow = np.max(row[A],axis=0)
        first = end[m-1]+1
        cuts = np.searchsorted(keys, np.arange(first,end[m]+1), side='right')
        for bid, count in enumerate(cuts,first):
            if count == 0:
                continue
            count = int(count)
            tested += count
            J = np.maximum(maxrow[:count],row[bid])
            v = low[J,bid]
            for col in A:
                v += low[J,col[:count]]
            bad = np.flatnonzero(v <= t_scaled[J])
            schur += count-len(bad)
            if not len(bad):
                continue

            # Failed Schur tests are unresolved. Try a separate exact inertia
            # certificate at s=(h-2-W)/D. R > beta > s+1/4096.
            # Sum the negative inertias of the branches, truncated individually
            # at 2, and certify a positive final centroid pivot.
            K = J[bad]
            sp = hs[K]-W-2
            neg = (r1[bid]>sp).astype(np.int16)
            neg += r2[bid]>sp
            v = upp[K,bid]
            for col in A:
                ix = col[bad]
                neg += r1[ix]>sp
                neg += r2[ix]>sp
                v += upp[K,ix]
            ok = (neg == 1) & (v <= s_scaled[K])
            inertia += int(ok.sum())
            for ix in bad[~ok]:
                surv.append((bid,)+tuple(map(int,A[:,ix])))
    totals.append((tested,schur,inertia,tested-schur-inertia))
    print("largest branch",m,"tested/schur/inertia/unresolved",totals[-1],
          "seconds",round(monotonic()-start,1),flush=True)

assert sum(a for a,_,_,_ in totals[:-1]) == 27940136
assert totals[-1][0] == 11359761
assert sum(a-b-c for a,b,c,_ in totals) == len(surv)
print("TOTAL", tuple(map(int,np.sum(totals,axis=0))), flush=True)

def edges_from_branches(ch):
    edges = []
    def visit(v,children):
        for i in children:
            w = len(edges)+1
            edges.append((v,w))
            visit(w,kids[i])
    visit(0,ch)
    assert len(edges) == 23
    return edges

def data(edges):
    adj = [[] for _ in range(24)]
    for v,w in edges:
        adj[v].append(w)
        adj[w].append(v)
    def code(v,u):
        return '('+''.join(sorted(code(w,v) for w in adj[v] if w!=u))+')'
    def polynomial(v,u):
        return root_pair(polynomial(w,v) for w in adj[v] if w!=u)
    return min(code(v,-1) for v in range(24)),polynomial(0,-1)[0]

def cert(p):
    h1,h2 = ceiling(p,FB,1),ceiling(p,FB,2)
    a = scaled(p,FB)
    counts = tuple(above(a,z) for z in (h1-2,h1,h2-2,h2))
    assert counts[0] >= 1 and counts[1] == 0 and counts[2] >= 2 and counts[3] < 2
    return (h1-h2-2,h1-h2+2,h1,h2,counts)

comets = defaultdict(list)
results = {}
for k in range(12):
    l = 24-2*k
    edges = ([(i,i+1) for i in range(l-1)] +
             [(0,l+i) for i in range(k)] +
             [(l-1,l+k+i) for i in range(k)])
    key,p = data(edges)
    comets[key].append(k)
    results[key] = (cert(p),edges)
    print("COMET",k,"(gapLo,gapHi,lambda1Hi,lambda2Hi,counts) at 2^50",cert(p))

seen = set()
for ch in surv:
    edges = edges_from_branches(ch)
    key,p = data(edges)
    assert key not in seen and p == root_pair(pq[i] for i in ch)[0]
    seen.add(key)
    results[key] = (cert(p),edges)

ordered = sorted(results,key=lambda key:results[key][0][0])
for key in ordered:
    if key in seen:
        print("SURVIVOR", "comet k="+str(comets[key]) if key in comets else "NONCOMET",
              results[key][0], "" if key in comets else results[key][1])
best = ordered[0]
besthi = results[best][0][1]
assert best in seen and besthi < F//4096
assert all(besthi < results[key][0][0] for key in ordered[1:])
print("UNIQUE MINIMUM",comets.get(best,"noncomet"),results[best],
      "screen cutoff numerator",F//4096,"seconds",round(monotonic()-start,1))
```
