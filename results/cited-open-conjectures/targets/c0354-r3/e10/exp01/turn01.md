```python
from math import comb
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

pc = int.bit_count
def I(m, t):
    e = (m-t) % 2
    return (1 << e) * sum(comb(m-e, j) for j in range((m-e-t)//2+1))

products = [(I(m, 2)*I(36-m, 6), m) for m in range(2, 31)]
P = max(v for v, m in products)
print("product", P, "maximizing left sizes", [m for v, m in products if v == P])

# Shifts between two D coordinates preserve full L,R cells, cardinality,
# intersection and union. Thus it suffices to search D-left-shifted families.
# Compute both minima over the forced shifts by literal enumeration on D.
ideals = []
for z in range(32):
    ideals.append([y for y in range(32) if pc(y) == pc(z) and
                   all(pc(y & ((1 << h)-1)) >= pc(z & ((1 << h)-1))
                       for h in range(1, 6))])
di = np.array([[min(pc(x & y) for x in ideals[z] for y in ideals[t])
                for t in range(32)] for z in range(32)], dtype=np.int16)
du = np.array([[min(5-pc(x | y) for x in ideals[z] for y in ideals[t])
                for t in range(32)] for z in range(32)], dtype=np.int16)

C = [(a,z,b) for a in range(6) for z in range(32) for b in range(27)]
def raw(x, y):
    a,z,b = x
    c,t,d = y
    return (max(0,5-a-c)+pc(z&t)+max(0,b+d-26),
            max(0,a+c-5)+5-pc(z|t)+max(0,26-b-d))
def bench(x):
    a,z,b = x
    return a <= pc(z & 7) and b <= 11-pc(z & 24)
def weight(x):
    return comb(5,x[0])*comb(26,x[2])

C = [x for x in C if (lambda m: m[0]>=2 and m[1]>=6)(raw(x,x))]
nraw = len(C)
C = [(a,z,b) for a,z,b in C
     if max(0,5-2*a)+int(di[z,z])+max(0,2*b-26)>=2
     and max(0,2*a-5)+int(du[z,z])+max(0,26-2*b)>=6]
a,z,b = np.array(C,dtype=np.int16).T
aa,bb = a[:,None]+a,b[:,None]+b
bad = ((np.maximum(0,5-aa)+di[z[:,None],z]+np.maximum(0,bb-26)<2) |
       (np.maximum(0,aa-5)+du[z[:,None],z]+np.maximum(0,26-bb)<6))
assert not bad.diagonal().any()
groups = {}
for i, row in enumerate(np.packbits(bad,axis=1,bitorder="little")):
    x = C[i]
    key = (bench(x), x[0]>pc(x[1]&7), row.tobytes())
    groups.setdefault(key,[]).append(i)
G = list(groups.values())
rep = [s[0] for s in G]
bad = bad[np.ix_(rep,rep)]
N = [int.from_bytes(r.tobytes(),"little") for r in np.packbits(bad,axis=1,bitorder="little")]
W = np.array([sum(weight(C[k]) for k in s) for s in G],dtype=np.int64)
A = np.array([bench(C[i]) for i in rep])
pin = [j for j,i in enumerate(rep) if C[i][0] > pc(C[i][1]&7)]
assert int(W[A].sum()) == P == 4305482709 and not bad[np.ix_(A,A)].any()
print("cells raw-self / shifted-self / benchmark", nraw,len(C),sum(map(bench,C)))
print("quotient vertices / benchmark vertices / pin vertices",len(G),int(A.sum()),len(pin))

# In a maximal independent set, selecting v forces every u with N(u) subset
# of N(v): u is compatible with every selected vertex. Consequently a pin
# forces an inclusion-minimal pin neighborhood. This does not equate any
# distinct D traces or impose rectangular sections.
mins = []
for i in sorted(pin,key=lambda i:(N[i].bit_count(),i)):
    if not any((N[j] & ~N[i]) == 0 for j in mins):
        mins.append(i)
forced_by = {i:np.array([(N[i] & ~n)==0 for n in N]) for i in mins}
mins.sort(key=lambda i:-int(W[forced_by[i] & ~A].sum()))
print("minimal pin neighborhoods",len(mins),flush=True)

def closure(available):
    ins = np.flatnonzero(available & ~A)
    old = np.flatnonzero(available & A)
    x,y = np.nonzero(bad[np.ix_(ins,old)])
    l,r = len(ins),len(old)
    s,t = l+r,l+r+1
    # A crossing conflict link is costlier than moving its cheaper endpoint.
    caps = np.r_[W[ins],W[old],np.minimum(W[ins[x]],W[old[y]])+1]
    assert int(caps.max(initial=0)) < 2**31
    cap = csr_matrix((caps.astype(np.int32),
                     (np.r_[np.full(l,s),l+np.arange(r),x],
                      np.r_[np.arange(l),np.full(r,t),l+y])), shape=(t+1,t+1))
    flow = maximum_flow(cap,s,t)
    residual = cap-flow.flow
    residual.eliminate_zeros()
    reach = np.zeros(t+1,dtype=bool)
    reach[breadth_first_order(residual,s,directed=True,return_predecessors=False)] = True
    assert not reach[t]
    chosen = np.r_[ins[reach[:l]],old[~reach[l:l+r]]]
    upper = int(W[chosen].sum())
    assert upper == int(W[available].sum())-int(flow.flow_value)
    assert not bad[np.ix_(ins[reach[:l]],old[~reach[l:l+r]])].any()
    return upper,chosen

def certificate(chosen):
    T = [C[k] for j in chosen if not A[j] for k in G[j]]
    keep = [x for x in C if bench(x) and all(
        (lambda m:m[0]>=2 and m[1]>=6)(raw(x,y)) for y in T)]
    F = T+keep
    mi,mu = 36,36
    for j,x in enumerate(F):
        for k in range(j+1):
            h,u = raw(x,F[k])
            mi,mu = min(mi,h),min(mu,u)
    size = sum(map(weight,F))
    assert mi>=2 and mu>=6 and size>P
    # Each hex integer lists included b's by its set bits.
    def encode(S):
        d = {}
        for a,z,b in S:
            d[a,z] = d.get((a,z),0) | (1<<b)
        return [(a,z,hex(v)) for (a,z),v in sorted(d.items())]
    print("WITNESS size / minimum intersection / minimum outside union",size,mi,mu)
    print("T",encode(T))
    print("A minus actual raw neighborhood",encode(keep),flush=True)

avail = np.ones(len(G),dtype=bool)
live = []
closed = 0
start = monotonic()
for j,i in enumerate(mins):
    v = avail & ~bad[i]
    assert v[i]
    upper,chosen = closure(v)
    if upper>P:
        edges = int(bad[np.ix_(chosen,chosen)].sum())//2
        live.append((j,C[rep[i]],upper-P,edges))
        if not edges:
            certificate(chosen)
            break
    else:
        closed += 1
    # Partition maximal families by their first present minimal pin.
    avail &= ~forced_by[i]
else:
    upper,chosen = closure(avail)
    print("no-pin closure gain (before using fixed-eight-block bound)",upper-P)
print("pinned roots closed by first cuts",closed,"positive relaxations",len(live))
print("live roots: (order, pin, relaxed gain, internal conflict edges)",live)
print("seconds",round(monotonic()-start,2),flush=True)
```
