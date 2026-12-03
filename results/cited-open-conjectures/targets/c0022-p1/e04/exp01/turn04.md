```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
import numpy as np
import sympy as S

# Reconstruct the binary Golay catalogue entries (BCN, §§11.3E-H)
# and test their nearby punctured, shortened, folded and halved forms.
# Realizability and distance-regularity are checked on actual Cayley graphs.
g = sum(1 << i for i in (0, 1, 5, 6, 7, 9, 11))
C23 = [0]
for i in range(12):
    C23 += [w ^ (g << i) for w in C23]
C24 = [w | ((w.bit_count() & 1) << 23) for w in C23]
assert Counter(w.bit_count() for w in C24) == {0:1, 8:759, 12:2576, 16:759, 24:1}

def quotient_units(code, n):
    piv = {}
    for a in code:
        while a:
            h = a.bit_length()-1
            if h not in piv:
                piv[h] = a
                break
            a ^= piv[h]
    assert len(code) == 1 << len(piv)
    free = [j for j in range(n) if j not in piv]
    def syndrome(a):
        for h in sorted(piv, reverse=True):
            if (a >> h) & 1:
                a ^= piv[h]
        return sum(((a >> j) & 1) << i for i,j in enumerate(free))
    return 1 << len(free), tuple(syndrome(1 << j) for j in range(n))

def cayley_shells(N, steps):
    steps = np.array(sorted(set(steps)-{0}), dtype=np.int32)
    assert len(steps) > 0
    dist = np.full(N, -1, dtype=np.int16)
    dist[0] = 0
    shell = np.array([0], dtype=np.int32)
    d = 0
    while len(shell):
        nxt = np.unique(np.bitwise_xor.outer(shell, steps))
        shell = nxt[dist[nxt] < 0]
        if len(shell):
            d += 1
            dist[shell] = d
    if d < 5:
        return "small", None
    # In a weight-two graph use the connected component of zero. Translations
    # are transitive on that component, so one root certifies all roots.
    verts = np.flatnonzero(dist >= 0)
    levels = dist[verts]
    back = np.zeros(len(verts), dtype=np.int32)
    fwd = back.copy()
    for a in steps:
        dif = dist[verts ^ a]-levels
        assert np.all(abs(dif) <= 1)
        back += dif == -1
        fwd += dif == 1
    b,c = [],[]
    for i in range(d+1):
        ids = levels == i
        for counts in (fwd,back):
            if counts[ids].min() != counts[ids].max():
                return "non-DR", None
        b.append(int(fwd[ids][0]))
        c.append(int(back[ids][0]))
    return "DR", (tuple(b[:-1]),tuple(c[1:]),len(verts),steps)

x = S.symbols("x")
def certificate(N,b,c,steps):
    d,k = len(b),b[0]
    b,c = b+(0,), (0,)+c
    a = [k-b[i]-c[i] for i in range(d+1)]
    # All Fourier eigenvalues are integers. Disconnected components, when
    # present, are isomorphic translates, so this gives their spectrum too.
    vals = np.zeros(N, dtype=np.int32)
    vals[steps] = 1
    h = 1
    while h < N:
        blocks = vals.reshape(-1,2*h)
        left,right = blocks[:,:h].copy(),blocks[:,h:].copy()
        blocks[:,:h],blocks[:,h:] = left+right,left-right
        h *= 2
    roots = sorted(set(map(int,vals)))
    assert roots[-1] == k and len(roots) == d+1
    p,q = S.Poly(0,x),S.Poly(1,x)
    for i in range(d+1):
        p,q = q,S.Poly(x-a[i],x)*q-(b[i-1]*c[i] if i else 0)*p
    assert all(q.eval(v)==0 for v in roots)
    th = roots[-2]
    u = [F(1),F(th,k)]
    for i in range(1,d):
        u.append(((th-a[i])*u[i]-c[i]*u[i-1])/b[i])
    assert (th-a[d])*u[d] == c[d]*u[d-1]
    assert all(y>z for y,z in zip(u,u[1:]))
    R = {i:i*i*(1-u[1])/(1-u[i]) for i in range(d//2+1,d+1)}
    e = max((d-1,d),key=R.get)
    j = max(range(d//2+1,d-1),key=R.get)
    signs = tuple(((R[i]>R[d-1])-(R[i]<R[d-1]),
                   (R[i]>R[d])-(R[i]<R[d])) for i in range(d//2+1,d-1))
    return th,R,j,e,R[j]/R[e],signs

counts = Counter()
found = defaultdict(list)
results = {}
for total in range(6):
    for s in range(total+1):
        t,n = total-s,24-total
        # Shorten on the first s positions, then puncture on the next t.
        # M24 is 5-transitive, so these exhaust choices through five positions.
        base = {w >> total for w in C24 if not w & ((1<<s)-1)}
        for fold in (False,True):
            code = base if not fold else base | {w ^ ((1<<n)-1) for w in base}
            for even in (False,True):
                C = code if not even else {w for w in code if w.bit_count()%2==0}
                N,units = quotient_units(C,n)
                for weight in (1,2):
                    steps = units if weight==1 else [a^b for a,b in combinations(units,2)]
                    status,row = cayley_shells(N,steps)
                    counts[status] += 1
                    if row is None:
                        continue
                    b,c,order,steps = row
                    key = b,c
                    found[key].append((s,t,int(fold),int(even),weight))
                    if key not in results:
                        results[key] = (order,certificate(N,b,c,steps))
print("Construction labels (s,t,fold,even,step weight); total:",dict(counts))
print("Distinct verified diameter >=5 arrays:",len(found))
for key,labels in sorted(found.items(),key=lambda item:(len(item[0][0]),item[0])):
    order,(th,R,j,e,ratio,signs) = results[key]
    print("first construction",labels[0],"of",len(labels),"| order",order,
          "| IA",key,"| theta1",th,"| scores",tuple(map(str,R.values())),
          "| sign pairs",signs,"| best interior/endpoint",j,e,str(ratio),
          "| STRICT WITNESS" if ratio>1 else "")
```
