```python
from itertools import combinations, permutations, product
import numpy as np

E = 127
def mask(s):
    return sum(1 << (int(i)-1) for i in s)

T = list(map(mask, ("123","145","167","246","257","347","356")))
U = [E ^ t for t in T]
P = T + U
pt = [1 << i for i in range(7)]
L = [i|j for i,j in combinations(pt,2)]
color = [next(i for i,t in enumerate(T) if l&t == l) for l in L]
inside = np.array([[int(l&p == l) for l in L] for p in P])
inc = np.array([[int(bool(p&i)) for i in pt] for p in P])
through = [[j for j,p in enumerate(U) if l&p == l] for l in L]
aut = []
for pi in permutations(pt):
    images = [sum(pi[i] for i,x in enumerate(pt) if x&t) for t in T]
    if set(images) == set(T):
        aut.append([T.index(x) for x in images])
aut = np.array(aut)
assert len(aut) == 168

digits = np.array(list(product(range(3),repeat=7)),dtype=np.int64)
powers = 3**np.arange(6,-1,-1)
def representatives(group):
    images = digits[:,group] @ powers
    ids, counts = np.unique(images.min(axis=1),return_counts=True)
    return ids, counts
def C2(x): return x*(x-1)//2
def C3(x): return x*(x-1)*(x-2)//6

# For each pair-color vector s in {0,1,2}^7, allow every plane
# independently to increase by 0, 1, or 2 above its local lower bound.
# Search ALL integer a, not just a window about the seed.
sids, smults = representatives(aut)
stats = {}
examples = {}
for si,sw in zip(sids,smults):
    s = digits[si]
    cs = s[color]
    stab = aut[np.all(s[aut] == s,axis=1)]
    tids, tw = representatives(stab)
    t = 2*s + digits[tids]
    weights = tw*sw
    star = np.array([[sum(int(c) for l,c in zip(L,cs) if l&p==l and l&i)
                      for i in pt] for p in P])
    base = np.array([sum(int(c) for l,c in zip(L,cs) if l&i) for i in pt])
    lo = []
    for j,u0 in enumerate(U):
        matching = max(int(cs[x]+cs[y]) for x,y in combinations(range(21),2)
                       if not L[x]&L[y] and L[x]|L[y] == u0)
        lo.append(max(star[7+j].max(),matching))
    u = np.array(lo)+digits
    # Necessary demands from intervals [p,E]. Three triples through
    # p partition the six other elements; the four complements cover twice.
    at = (t@inc[:7]).max(axis=1)
    au = ((u@inc[7:]+1)//2).max(axis=1)
    for j,p in enumerate(P):
        incidx = np.flatnonzero(inc[j])
        residual = (base[incidx]-star[j,incidx]).max()
        if j<7: at = np.maximum(at,t[:,j]+residual)
        else: au = np.maximum(au,u[:,j-7]+residual)
    # [0,E]: T_i and its complement are disjoint. [L,E]:
    # the three incident planes partition E-L after removing L.
    ucaps = u.copy()
    for i,(j,k) in zip(color,through):
        ucaps[:,i] = np.maximum(ucaps[:,i],u[:,j]+u[:,k]-2*s[i])
    threshold = np.max(t[:,aut[:,[0,1,3,2]]].sum(axis=2)
                       -s[aut[:,3]]-s[aut[:,2]],axis=1)
    c2 = C2(cs)
    qlin = int(c2.sum())
    qconst = -3*qlin-4*C3(cs).sum()
    vlin = 3*(cs**2).sum()
    vconst = -4*(cs**3).sum()
    qcoeff = inside@c2
    vcoeff = 3*(inside@(cs**2))
    qt = t@qcoeff[:7] - C3(t).sum(axis=1)
    qu = u@qcoeff[7:] - C3(u).sum(axis=1) + qconst
    vt = t@vcoeff[:7] - (t**3).sum(axis=1)
    vu = u@vcoeff[7:] - (u**3).sum(axis=1) + vconst
    for start in range(0,len(u),128):
        sl = slice(start,min(start+128,len(u)))
        a = np.maximum(np.maximum(at[:,None],au[None,sl]),1)
        for i in range(7):
            a = np.maximum(a,t[:,i,None]+ucaps[None,sl,i])
        # Q(a+1)-Q(a) = C(a-1,2)-qlin and is nondecreasing here.
        assert C2(a.min()-1) >= qlin
        vc = vt[:,None]+vu[None,sl]
        V = a**3-vlin*a+vc
        while np.any(V<=0):
            a += (V<=0)
            V = a**3-vlin*a+vc
        Q = C3(a-1)-qlin*a+qt[:,None]+qu[None,sl]
        assert Q.dtype == np.int64
        prized = a < threshold[:,None]
        asym2 = s.max()==2 and s.min()!=s.max()
        for key,ok in (("all",np.ones_like(prized)),("priority",prized),
                       ("asymmetric-max2",None if not asym2 else np.ones_like(prized)),
                       ("asymmetric-max2-priority",None if not asym2 else prized)):
            if ok is None or not ok.any(): continue
            r = stats.setdefault(key,[0,0,0])
            r[0] += int(weights @ ok.sum(axis=1))
            r[1] += int(weights @ ((Q<0)&ok).sum(axis=1))
            r[2] += int(weights @ ((Q==0)&ok).sum(axis=1))
            ii,jj = np.unravel_index(np.argmin(np.where(ok,Q,10**9)),Q.shape)
            ex = (int(Q[ii,jj]),int(V[ii,jj]),int(a[ii,jj]),tuple(map(int,s)),
                  tuple(map(int,t[ii])),tuple(map(int,u[start+jj])),int(threshold[ii]))
            if key not in examples or ex < examples[key]: examples[key]=ex
assert stats["all"][0] == 3**21
print("s-orbits",len(sids),"labelled assignments",3**21)
for key in stats:
    print(key,"[screened, negative lower-bound Q, zero lower-bound Q]",stats[key])
    print("minimum (Q,V,a,s,triple weights,complement weights,priority RHS)",examples[key])
```
