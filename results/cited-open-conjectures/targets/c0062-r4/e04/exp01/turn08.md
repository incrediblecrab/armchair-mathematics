```python
from collections import Counter
from itertools import accumulate, combinations, permutations, product
from math import comb
from time import monotonic
import numpy as np

# Compare the first two reversed k-strips from the exact Macdonald
# eigen-equation against an independent first-order perturbation of the
# Hall scalar product. The latter also gives a uniform positivity criterion.
pairs = list(combinations(range(4), 2))
delta = (3, 2, 1, 0)
pp = [(p, (-1)**sum(p[i] < p[j] for i,j in pairs))
      for p in permutations(delta) if p != delta]

def check(r, k):
    lam = (3*r, 2*r, r, 0)
    n = 6*r
    A = sum(comb(w, 2) for w in lam)
    D = A*k + 10*r
    V = 2*k
    G = list(product(range(r+1), repeat=3))
    weights = [(3*r-a, 2*r+a-b, r+b-c, c) for a,b,c in G]
    ix = dict(zip(G, range(len(G))))
    targets = sorted({w for w in weights if w==tuple(sorted(w, reverse=True))}, reverse=True)
    seed = np.array([1], dtype=np.int64)
    for i,w in enumerate(lam):
        for j in range(1,w+1):
            h = k*(w-j)+1+sum(v>=j for v in lam[i+1:])
            a = np.zeros(len(seed)+h, dtype=np.int64)
            a[:len(seed)] = seed
            a[h:] -= seed
            seed = a
    assert n<63 and len(seed)==D+1
    J = {lam:seed}
    ht = {lam:max(-int(seed.min()),int(seed.max()))}
    E = [k*w+i for w,i in zip(lam,delta)]
    for mu in targets[1:]:
        den = Counter(k*w+i for w,i in zip(mu,delta))
        den.subtract(E)
        dd = sorted((d,c) for d,c in den.items() if c)
        s,lead = dd[0]
        assert abs(lead)==1
        rhs = Counter()
        for p,sg in pp:
            w = tuple(x+y-z for x,y,z in zip(mu,delta,p))
            if min(w)<0: continue
            nu = tuple(sorted(w,reverse=True))
            if nu not in J:
                assert any(x>y for x,y in zip(accumulate(nu), accumulate(lam)))
                continue
            for d in E: rhs[nu,d] += sg
            for x,y in zip(w,p): rhs[nu,k*x+y] -= sg
        bound = sum(abs(c)*ht[v] for (v,d),c in rhs.items())
        dtype = np.int64 if bound < 1<<63 else object
        a = np.zeros(D+1+max(dd[-1][0],max(d for v,d in rhs)), dtype=dtype)
        for (v,d),c in rhs.items():
            if c:
                b = J[v].astype(dtype,copy=False)
                a[d:d+len(b)] += c*b
        a = a.tolist()
        assert not any(a[:s])
        q = []
        for j in range(D+1):
            v = a[s+j]*lead
            q.append(v)
            if v:
                for d,c in dd[1:]: a[j+d] -= c*v
        assert not any(a[s+D+1:])
        ht[mu] = max(-min(q),max(q))
        J[mu] = np.array(q,dtype=np.int64 if ht[mu]<1<<63 else object)

    edges = {}
    for i,j in pairs:
        edges[i,j] = [(ix[g],ix[tuple(x-int(i<=u<j) for u,x in enumerate(g))])
                      for g in G if min(g[i:j])>0]
    def factor(F,ij,a,b):
        for h,l in reversed(edges[ij]):
            F[h,a:] -= F[l,:V-a] if a<=V else F[l,:0]
        for h,l in edges[ij]:
            F[h,b:] += F[l,:V-b] if b<=V else F[l,:0]

    # Reversal of integral J by simultaneous parameter inversion; z_i -> t*z_i.
    direct = np.zeros((len(G),V),dtype=object)
    for h,(g,w) in enumerate(zip(G,weights)):
        v = tuple(sorted(w,reverse=True))
        b = sum(g)
        if b<V and v in J:
            direct[h,b:] = J[v][:V-b]
    for i,j in pairs: factor(direct,(i,j),j-i,j-i-1)
    for _ in range(n): direct = direct.cumsum(axis=1)

    # Parabolic Weyl formula for P_rho(t) times the reversed extraction kernel.
    # An inverted pair contributes t, a tied pair uses numerator exponent j-i,
    # and a descending pair uses numerator exponent j-i+1.
    def chamber(rho):
        out = np.zeros_like(direct)
        for w in set(permutations(rho)):
            g = tuple(accumulate(x-y for x,y in zip(lam,w)))[:3]
            shift = sum(g)+sum(w[i]<w[j] for i,j in pairs)
            if g not in ix or shift>=V: continue
            f = np.zeros_like(out)
            f[ix[g],shift] = 1
            for i,j in pairs:
                if w[i]>=w[j]:
                    factor(f,(i,j),j-i+int(w[i]>w[j]),j-i-1)
            out += f
        return out
    base = chamber(lam)
    pred = base.copy()
    pred[:,k+1:] -= 3*base[:,:V-k-1]
    for i,j in pairs:
        v = list(lam)
        v[i] -= 1
        v[j] += 1
        mult = v.count(v[j])
        b = chamber(tuple(v))
        pred[:,k:] += b[:,:V-k]
        pred[:,k+mult:] -= b[:,:max(0,V-k-mult)]
    for _ in range(n-3): pred = pred.cumsum(axis=1)
    valid = [h for h,w in enumerate(weights) if w in J]
    assert np.array_equal(direct[valid],pred[valid]), (r,k)
    assert np.all(pred[valid]>0)
    corner = pred[ix[r,r,r]]
    return len(valid)*V, tuple(map(int,corner[:3])), int(corner[-1])

s = monotonic()
count = 0
for r in range(2,9):
    for k in (2,2*r+1):
        nn,first,last = check(r,k)
        count += nn
        print("r,k,matched positive top coefficients",r,k,nn,
              "corner codegrees 0,1,2 and 2k-1",first,last,
              "elapsed",round(monotonic()-s,1),flush=True)
print("matched",count)

# In length m<=r+3, the prefix hypothesis bounds height by H below.
# Distinct active roots cost their lengths, even before accounting for
# the Weyl permutation. Count how many fit under this necessary condition.
good = []
for r in range(2,101):
    H = 3*r+comb(r,2)
    m = r+3
    costs = sorted(j-i for i in range(m) for j in range(i+1,m))
    smax = sum(h<=H for h in accumulate(costs))
    if 6*r-3-smax >= 3: good.append(r)
print("r through 100 for which the height budget alone leaves at least three "
      "normalizing denominators in every summand:",good)

degrees = [
    [7068],[56876],[38305,54605,70905,87205,152405],
    [137616,197776,257936,318096,378256,679056],
    [433424,626240,819056,1204688,1397504,2554400],
    [1166165,1691347,2216529,3792075,4317257,7993531],
    [2906295,4227055,5547815,10830855,12151615,22717695]]
positive = [
    [6356],[52840],[35469,51130,66791,82452,145096],
    [128577,186808,245039,303270,361501,652656],
    [407309,594802,782295,1157281,1344774,2469732],
    [1100539,1612997,2125455,3662829,4175287,7762493],
    [2751155,4043105,5335055,10502855,11794805,22130405]]
print("requested full-box polynomials/degrees/positive",
      sum(a*b for a,b in zip([19,59,163,376,824,1631,3115],[4,4,5,6,6,6,6])),
      sum(map(sum,degrees)),sum(map(sum,positive)))
```
