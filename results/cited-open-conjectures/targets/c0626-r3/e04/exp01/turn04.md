```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import time
import numpy as np

# Lift the surviving ternary kernels, now using margins not divisible by 3.
# Over Z/9, Smith reduction of any 5 x 8 label-difference matrix leaves
# at least three free kernel coordinates. Their reductions span a 3-space K.
# Above each t in K, the free kernel contains an entire translate of 3K.
# Hence if attained margins above t meet every such translate, K is excluded.

@lru_cache(maxsize=4096)
def comp(s,caps):
    if not caps:
        return ((),) if s == 0 else ()
    return tuple((a,)+b for a in range(max(0,s-sum(caps[1:])),min(s,caps[0])+1)
                 for b in comp(s-a,caps[1:]))

def canonical(p):
    return min(tuple(sorted(p)),tuple(sorted((b,a) for a,b in p)))

orbits = Counter()
for d in comp(11,(6,)*8):
    orbits[canonical(tuple((8-d[i],8-d[i+1]) for i in range(0,8,2)))] += 15
assert len(orbits)==775 and sum(orbits.values())==437760

def digits(n):
    return (np.arange(3**n)[:,None]//(3**np.arange(n)))%3

D = [digits(n) for n in range(9)]
R,C = D[3],D[5]
wr,wc = 3**np.arange(3),3**np.arange(5)
radd = ((R[:,None]+R)%3)@wr
cadd = ((C[:,None]+C)%3)@wc
def add(u,v):
    return 27*cadd[u//27,v//27]+radd[u%27,v%27]
neg = ((-D[8])%3)@(3**np.arange(8))
carry = ((-(D[8]!=0).astype(int))%3)@(3**np.arange(8))
M = np.array([[(m>>i)&1 for i in range(4)] for m in range(1,15)])

def realized(x,t):
    # At t, record the HIGH base-3 digit vector of each attainable margin.
    # Eight coordinates omit row 3 and column 1, determined by total 45.
    r = list(R[t%27])
    r = np.array(r+[(-sum(r))%3])
    c = list(C[t//27])
    c = np.array([c[0],(-sum(c))%3]+c[1:])
    rs = np.array(comp((45-int(r.sum()))//3,tuple(map(int,(x.sum(1)-r)//3))),dtype=int)
    cs = np.array(comp((45-int(c.sum()))//3,tuple(map(int,(x.sum(0)-c)//3))),dtype=int)
    h = np.zeros(6561,dtype=bool)
    if not len(rs) or not len(cs):
        return h
    rid = (rs[:,:3]%3)@wr
    cid = (cs[:,[0,2,3,4,5]]%3)@wc
    req = (3*rs+r)@M.T
    cols = 3*cs+c
    ok = np.ones((len(cs),len(rs)),dtype=bool)
    for i,cap in enumerate(M@x):
        avail = np.minimum(cols,cap).sum(axis=1)
        ok &= avail[:,None]>=req[:,i]
    h[(27*cid[:,None]+rid)[ok]] = True
    return h

def spaces(n,k):
    result = []
    for piv in combinations(range(n),k):
        free = [(i,j) for i in range(k) for j in range(piv[i]+1,n) if j not in piv]
        for vals in product(range(3),repeat=len(free)):
            b = np.zeros((k,n),dtype=int)
            for i,j in enumerate(piv):
                b[i,j] = 1
            for (i,j),v in zip(free,vals):
                b[i,j] = v
            result.append((D[k]@b%3)@(3**np.arange(n)))
    return np.array(result)

Ps = [spaces(5,d) for d in range(4)]
Ws = []
for d in range(4):
    groups = []
    for W in spaces(3,3-d):
        cosets = radd[:,W]
        reps = np.unique(cosets.min(axis=1))
        masks = (1<<cosets).sum(axis=1)
        groups.append((W,reps,masks))
    Ws.append(groups)

def avoiding_kernels(h):
    bits = (h|h[neg]).reshape(243,27)@(1<<np.arange(27))
    for d,groups in enumerate(Ws):
        for W,reps,masks in groups:
            if bits[0]&masks[0]:
                continue
            full = ((bits[:,None]&masks[reps])!=0).all(axis=1)
            for P in Ps[d][~full[Ps[d]].any(axis=1)]:
                # A linear graph P -> row space/W is specified by the
                # cosets above the d basis points; try every such graph.
                opts = [reps[(bits[P[3**i]]&masks[reps])==0] for i in range(d)]
                for v in product(*opts):
                    s = (D[d]@R[np.array(v,dtype=int)]%3)@wr
                    if not (bits[P]&masks[s]).any():
                        K = (27*P[:,None]+radd[s[:,None],W]).ravel()
                        assert len(np.unique(K))==27 and not h[K].any()
                        yield K

def missing_translate(h,K):
    a = np.flatnonzero(~h)
    for k in K:
        a = a[~h[add(a,k)]]
        if not len(a):
            return False
    return True

def test(p):
    x = np.array([[a,b,2,2,2,2] for a,b in p])
    h0 = realized(x,0)
    if p == ((2,3),(8,8),(8,8),(8,8)):
        assert h0.sum()==6451
    cache = {}
    seen = remaining = 0
    for K in avoiding_kernels(h0):
        seen += 1
        ts = sorted((int(t) for t in K if 0<t<neg[t]),
                    key=lambda t:(t not in cache,-np.count_nonzero(D[8][t,4:]),t))
        for t in ts:
            if t not in cache:
                h = realized(x,t)
                # If -([t]+3v) is attained that also hits the kernel.
                # Its high digits are -v-1_{t_i != 0}, coordinatewise.
                h |= realized(x,int(neg[t]))[add(carry[t],neg)]
                cache[t] = h
            if not missing_translate(cache[t],K):
                break
        else:
            remaining += 1
    return seen,remaining,len(cache)

start = time.monotonic()
patterns, labelled = Counter(), Counter()
ks = kept = checks = 0
examples = set()
for i,(p,mult) in enumerate(sorted(orbits.items())):
    n,f,c = test(p)
    ks += n
    kept += f
    checks += c
    key = "survives" if f else ("excluded by lift" if n else "excluded mod 3")
    patterns[key] += 1
    labelled[key] += mult
    if key not in examples:
        examples.add(key)
        print("first",key,p,"avoiding ternary kernels",n,
              "after testing all cosets at individual residues",f,"residues tested",c,flush=True)
    if time.monotonic()-start>245:
        break
print("processed",i+1,"of",len(orbits),"orbits:",dict(patterns),
      "labelled:",dict(labelled),"ternary kernels",ks,
      "surviving lift sieve",kept,"paired residue layers computed",checks)
```
