```python
from math import comb, factorial, prod
from functools import cache
from fractions import Fraction
from itertools import product
from pathlib import Path
import tempfile, json, gzip
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

out = Path(tempfile.mkdtemp(prefix="trade17-", dir="."))
print("certificate directory:", out, flush=True)

@cache
def L(m, r):
    return sum(comb(m, i) for i in range(r + 1))

@cache
def K(m, t):
    if t == 0:
        return 1 << m
    r, e = divmod(m - t, 2)
    return (1 << e) * L(t + 2*r, r)

def benchmarks(p, q):
    return [2*L(p+2*r, r)*L(q+16-2*r, 8-r) for r in range(9)]

# Independently compute the small unrestricted layer caps, without using
# any non-replayed optimum from the log.
def small_caps(d, parameters):
    s = d // 2
    v = []
    for S in range(1 << d):
        k = S.bit_count()
        f = tuple((S & ((1 << j)-1)).bit_count() for j in range(d+1))
        m = max(2*x-j for j,x in enumerate(f))
        for a in range(s+1):
            for b in range(s-a+1):
                if m >= max(2*a, 2*k+2*b-d):
                    v.append((a,S,b,k,f))
    adj = [0]*len(v)
    for i,(a,S,b,k,f) in enumerate(v):
        for h in range(i):
            A,T,B,l,g = v[h]
            z = max(a+A,k+l+b+B-d)
            if any(x+y-j >= z for j,(x,y) in enumerate(zip(f,g))):
                adj[i] |= 1 << h
                adj[h] |= 1 << i
    weights = [[comb(p,a)*comb(q,b) for a,S,b,k,f in v] for p,q in parameters]
    best = [0]*len(parameters)
    count = 0
    def visit(P, X, sums):
        nonlocal count
        if not P:
            if not X:
                count += 1
                for i,x in enumerate(sums):
                    if x > best[i]:
                        best[i] = x
            return
        pool = P | X
        # Any pivot is valid; sample up to eight to reduce Python overhead.
        candidates = []
        while pool and len(candidates) < 8:
            bit = pool & -pool
            pool ^= bit
            candidates.append(bit.bit_length()-1)
        u = max(candidates, key=lambda i:(P & adj[i]).bit_count())
        choices = P & ~adj[u]
        while choices:
            bit = choices & -choices
            choices ^= bit
            i = bit.bit_length()-1
            visit(P & adj[i], X & adj[i],
                  [x+w[i] for x,w in zip(sums,weights)])
            P ^= bit
            X |= bit
    visit((1 << len(v))-1, 0, [0]*len(parameters))
    print("cap replay: slack, vertices, maximal cliques, maxima:",
          d,len(v),count,list(zip(parameters,best)),flush=True)
    return dict(zip(parameters,best))

exact = {}
for d in (1,3,5,7):
    params = [(p,17-d-p) for p in range(2,(17-d)//2+1,2)]
    exact.update(small_caps(d,params))

H = {}
for a in range(9):
    for b in range(9-a):
        j = 8-a-b
        p,q = sorted((2*a,2*b))
        if p == 0:
            val = K(17,q)
        elif (p,q) in exact:
            val = exact[p,q]
        else:
            # Harris-Kleitman applied to the increasing and decreasing hulls.
            val = min(2*L(16,j), K(17,p)*K(17,q)//(1 << 17))
        H[a,b] = val

def ratio(coeff,x):
    return sum(Fraction(c,x**j) for j,c in enumerate(coeff,1))

# Diameter 17 in dimension 17 has NO restriction: H_00=2^17,
# not 2L(16,8). Check both the repaired and sharpened cutoff.
diam = [(2*L(16,j) if j<8 else 1 << 17)*factorial(j)*comb(9,j+1)
        for j in range(1,9)]
coeff = [sum(H[a,8-j-a]*factorial(8-a)//factorial(8-j-a)
             for a in range(9-j)) for j in range(1,9)]
def cutoff(c):
    x = 1
    while ratio(c,x) >= 1:
        x += 1
    return x+7
Q = cutoff(coeff)
for label,c in (("diameter, repaired",diam),("small caps",coeff)):
    q = cutoff(c)
    print(label,"coefficients",c,"first q",q,
          "R(q-7)",str(ratio(c,q-7)),"R(q-8)",str(ratio(c,q-8)),flush=True)

# Layer-prune before doing flows. A strict winner has at most one top
# type; its weight is bounded here by its actual binomial multiplicity.
bc = [[comb(p,a) for a in range(9)] for p in range(Q)]
ls = [[L(p+2*a,a) for a in range(9)] for p in range(Q)]
pruned = remaining = zero_pruned = 0
near = []
rows = []
for q in range(2,Q):
    cq = bc[q]
    lower = [sum(H[a,b]*cq[b] for b in range(8-a)) for a in range(8)]
    unresolved = []
    for p in range(2,q+1):
        cp = bc[p]
        bs = [2*x*y for x,y in zip(ls[p],reversed(ls[q]))]
        B = max(bs)
        low = sum(x*y for x,y in zip(cp,lower))
        zero_pruned += (low <= B)
        if low+max(x*y for x,y in zip(cp,reversed(cq))) <= B:
            pruned += 1
        else:
            remaining += 1
            unresolved.append(p)
            if q <= 12:
                order = sorted(range(9),key=lambda r:-bs[r])
                r,t = order[:2]
                near.append((Fraction(B-bs[t],B),p,q,r,t,B-bs[t]))
    # Store every survivor, compressed only into contiguous intervals.
    spans = []
    for p in unresolved:
        if spans and p == spans[-1][1]+1:
            spans[-1][1] = p
        else:
            spans.append([p,p])
    rows.append(spans)
assert pruned+remaining == (Q-1)*(Q-2)//2
print("finite sieve: cleared, unresolved, zero-top cleared:",
      pruned,remaining,zero_pruned,flush=True)
print("nearest split pairs (gap/B,p,q,r,t,integer gap):",
      [(str(g),p,q,r,t,z) for g,p,q,r,t,z in sorted(near)[:12]],flush=True)
with gzip.open(out/"sieve.json.gz","wt") as f:
    json.dump(dict(H=[[a,b,v] for (a,b),v in H.items()],coeff=coeff,
                   first_excluded_q=Q,unresolved_by_q_starting_at_2=rows),f)

# Exact trade subproblem: allow EVERY outsider belonging to another
# product Q, including arbitrary partial orbits and arbitrarily many
# replacements. All such outsiders are mutually compatible. A largest
# optimal closure is invariant under the common block permutations
# (the union of optimal closures is optimal), so the orbit min-cut is exact.
def trade(p,q,r,t):
    n = p+q+17
    cuts = sorted({0,n,p+2*r,p+2*r+1,p+2*t,p+2*t+1})
    sizes = [v-u for u,v in zip(cuts,cuts[1:])]
    def member(x,h):
        j = cuts.index(p+2*h)
        return sum(x[:j]) >= p+h and sum(x[j+1:]) <= 8-h
    def weight(x):
        return prod(comb(m,k) for k,m in zip(x,sizes))
    def conflict(x,y):
        return (sum(max(0,a+b-m) for a,b,m in zip(x,y,sizes)) < p or
                sum(max(0,m-a-b) for a,b,m in zip(x,y,sizes)) < q)
    P,O = [],[]
    for x in product(*(range(m+1) for m in sizes)):
        if member(x,r):
            P.append(x)
        elif member(x,t):
            O.append(x)
    wP,wO = list(map(weight,P)),list(map(weight,O))
    allsplits = [K(m,p)*K(n-m,q) for m in range(p,n-q+1)]
    B = max(allsplits)
    assert sum(wP) == B
    N,M = len(O),len(P)
    src,sink = N+M,N+M+1
    inf = sum(wO)+1
    assert max([inf]+wP) < 2**31
    edges = [(src,i,w) for i,w in enumerate(wO)]
    edges += [(N+j,sink,w) for j,w in enumerate(wP)]
    edges += [(i,N+j,inf) for i,x in enumerate(O) for j,y in enumerate(P)
              if conflict(x,y)]
    u,v,c = zip(*edges)
    G = csr_matrix((np.array(c,dtype=np.int64),(u,v)),shape=(sink+1,sink+1))
    flow = maximum_flow(G,src,sink)
    res = G-flow.flow
    res.eliminate_zeros()
    selected = set(map(int,breadth_first_order(res,src,return_predecessors=False)))
    ins = [i for i in range(N) if i in selected]
    dels = [j for j in range(M) if any(conflict(O[i],P[j]) for i in ins)]
    gain = sum(wO[i] for i in ins)-sum(wP[j] for j in dels)
    assert gain == sum(wO)-int(flow.flow_value)
    D = set(dels)
    family = [O[i] for i in ins]+[y for j,y in enumerate(P) if j not in D]
    if gain>0:
        assert all(not conflict(x,y) for i,x in enumerate(family) for y in family[i:])
        assert sum(map(weight,family)) == B+gain > max(allsplits)
        print("VERIFIED WIN",dict(n=n,p=p,q=q,blocks=sizes,types=family,
                                  counts=allsplits,weight=B+gain),flush=True)
    F = flow.flow.tocoo()
    cert = dict(p=p,q=q,r=r,t=t,blocks=sizes,outside_cells=O,product_cells=P,
                benchmark_by_m=allsplits,added=ins,deleted=dels,gain=gain,
                transfers=[[int(i),int(j)-N,int(w)] for i,j,w in zip(F.row,F.col,F.data)
                           if 0<=i<N and N<=j<N+M and w>0])
    with gzip.open(out/f"trade-{p}-{q}-{r}-{t}.json.gz","wt") as f:
        json.dump(cert,f)
    print("two-product flow: (n,p,q), r->t, outside weight, maxflow, exact gain:",
          (n,p,q),(r,t),sum(wO),int(flow.flow_value),gain,flush=True)

trade(4,4,4,3)
trade(4,4,4,5)
for g,p,q,r,t,z in sorted(near)[:8]:
    if (p,q)!=(4,4):
        trade(p,q,r,t)

# Size the unrestricted priority closure and its layer branches for the next run.
d = 17
S = np.arange(1 << d,dtype=np.int32)
pc = np.fromiter((i.bit_count() for i in range(1 << d)),dtype=np.int16)
pref = np.array([pc[S & ((1 << j)-1)] for j in range(d+1)])
k = pref[-1]
mx = (2*pref-np.arange(d+1)[:,None]).max(axis=0)
hist = {}
nt = npdt = 0
for a in range(5):
    for b in range(5):
        e = mx >= np.maximum(2*a,2*k+2*b-d)
        nt += int(e.sum())
        npdt += int((e & (pref[8]>=4+a) & (k-pref[9]+b<=4)).sum())
        for j in range(18):
            ix = 18*pref[j,e]+(k[e]-pref[j,e])
            C = np.bincount(ix,minlength=18*18).reshape(18,18)
            hist[a,b,j] = C[::-1,:].cumsum(axis=0)[::-1,:].cumsum(axis=1)
print("priority: product sizes",benchmarks(4,4),
      "self-passing types, product types, outside types:",nt,npdt,nt-npdt)
for ell in range(8,-1,-1):
    bounds = []
    for A in range(5):
        b0 = ell-A
        if not 0 <= b0 <= 4:
            continue
        for j in range(2*A,18-2*b0):
            ub = 0
            for a in range(5):
                for b in range(5):
                    if a+b>ell or (ell==8 and a+b==8):
                        continue
                    v = 17-j-b-b0
                    if v>=0:
                        num = int(hist[a,b,j][a+A,v])
                        ub += comb(4,a)*comb(4,b)*min(H[a,b],num)
            if ell==8:
                ub += comb(4,A)*comb(4,b0)
            bounds.append((ub,A,j,b0))
    unresolved = [x for x in bounds if x[0]>1260872]
    print("priority highest occupied a+b:",ell,
          "canonical-seed branches:",len(bounds),"unresolved:",len(unresolved),
          "largest upper bound and seed (a,prefix length,b):",max(bounds))
```
