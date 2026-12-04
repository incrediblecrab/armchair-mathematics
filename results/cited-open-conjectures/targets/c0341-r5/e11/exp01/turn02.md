```python
import json
from collections import Counter
from fractions import Fraction as Q
from math import gcd, lcm
import numpy as np
from scipy.optimize import linprog

with open("sixrim_four9_exact_data.json") as f:
    data = json.load(f)
masks, laws, disks = (data[k] for k in ("masks","laws","disks"))
certs, failures, worst_pair = [], [], None
opts, by_disk = Counter(), []
threshold = Q(3,7)

for di,F in enumerate(disks):
    edges = {tuple(sorted((u,v))) for C in F for u,v in zip(C,C[1:]+C[:1])}
    assert len(edges) == 21
    adj = [0]*18
    for u,v in edges:
        assert u != v
        adj[u] |= 1<<v
        adj[v] |= 1<<u
    # Independently check odd girth using shortest walks in the parity double cover.
    shortest = 100
    for root in range(18):
        queue, dist = [(root,0)], {(root,0):0}
        for u,p in queue:
            if (u,p) == (root,1):
                shortest = min(shortest,dist[u,p])
                break
            for v in range(18):
                if adj[u]>>v&1 and (v,1-p) not in dist:
                    dist[v,1-p] = dist[u,p]+1
                    queue.append((v,1-p))
    assert shortest == 9
    # For each rim trace list all inclusion-maximal compatible interior sets.
    # This loses nothing for an LP with interior lower bounds.
    nb = [0]*4096
    interior = []
    for s in range(4096):
        if s:
            bit = s & -s
            nb[s] = nb[s^bit] | adj[5+bit.bit_length()]
        if not (nb[s] & (s<<6)):
            interior.append(s)
    groups = []
    for m in masks:
        blocked = 0
        for i in range(6):
            if (m>>i)&1:
                blocked |= adj[i]
        groups.append([s for s in interior
                       if not (blocked & (m | (s<<6)))
                       and ((nb[s]>>6) | (blocked>>6) | s) == 4095])
    assert all(groups), ("incompatible trace",di)
    diskopts = []
    for li,law in enumerate(laws):
        J = [j for j,n in enumerate(law) if n]
        D = sum(law)
        cols = [(a,s) for a,j in enumerate(J) for s in groups[j]]
        N = len(cols)
        E = np.zeros((len(J),N+1))
        U = np.zeros((12,N+1))
        for c,(a,s) in enumerate(cols):
            E[a,c] = 1
            for i in range(12):
                U[i,c] = -((s>>i)&1)
        U[:,-1] = 1
        obj = np.zeros(N+1)
        obj[-1] = -1
        res = linprog(obj,A_ub=U,b_ub=np.zeros(12),A_eq=E,
                      b_eq=[law[j] for j in J],method="highs-ds")
        assert res.success, (di,li,res.message)

        # Floating point only locates witnesses. Check BOTH bounds as integers,
        # without trusting solver tolerances, reported objective or optimality.
        pos = [(a,s,Q(float(x)).limit_denominator(100000))
               for (a,s),x in zip(cols,res.x[:-1]) if x>1e-9]
        B = lcm(*(x.denominator for _,_,x in pos))
        mass = [(masks[J[a]],s,int(B*x)) for a,s,x in pos]
        marg = [0]*18
        trace = Counter()
        for m,s,n in mass:
            I = m | (s<<6)
            assert n>0 and all(not ((I>>u)&(I>>v)&1) for u,v in edges)
            trace[m] += n
            for v in range(18):
                marg[v] += n*((I>>v)&1)
        assert [trace[m] for m in masks] == [B*n for n in law]
        palette = B*D
        assert all(7*x == 3*palette for x in marg[:6])
        lower = Q(min(marg[6:]),palette)

        q = [Q(float(-x)).limit_denominator(100000) for x in res.ineqlin.marginals]
        L = lcm(*(v.denominator for v in q))
        w = [int(L*v) for v in q]
        assert min(w)>=0 and sum(w)>0
        g = gcd(*w)
        w = [v//g for v in w]
        wt = [0]*4096
        for s in range(1,4096):
            bit = s & -s
            wt[s] = wt[s^bit] + w[bit.bit_length()-1]
        h = [max(wt[s] for s in group) for group in groups]
        upper = Q(sum(n*v for n,v in zip(law,h)),D*sum(w))
        assert lower == upper, ("rational reconstruction",di,li,lower,upper)
        opts[lower] += 1
        diskopts.append(lower)
        certs.append([di,li,palette,mass,w,h])
        if worst_pair is None or lower < worst_pair[0]:
            worst_pair = lower,di,li
        if lower < threshold:
            failures.append((sum(w),di,li,w,h,str(lower)))
    by_disk.append(min(diskopts))

with open("sixrim_four9_extension_certificates.json","w") as f:
    json.dump(certs,f,separators=(",",":"))
print("certified aligned pairs",sum(opts.values()),"failures",len(failures),
      "disks with a failure",sum(v<threshold for v in by_disk))
print("exact optimal minimum interior marginal : pairs",
      [(str(v),n) for v,n in sorted(opts.items())])
print("worst", tuple(map(str,worst_pair)))
if failures:
    _,di,li,w,h,t = min(failures)
    print("separating example disk",di,"faces",disks[di])
    print("law",li,[(m,n,sum(laws[li])) for m,n in zip(masks,laws[li]) if n])
    print("weights at vertices 6..17",w,"conditional maxima in mask order",h)
    print("conditional expected maximum",
          Q(sum(n*v for n,v in zip(laws[li],h)),sum(laws[li])),
          "required",threshold*sum(w),"optimum minimum marginal",t)
```
