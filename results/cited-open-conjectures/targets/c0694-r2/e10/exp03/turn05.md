```python
from itertools import permutations, combinations, product
from collections import Counter, defaultdict
from functools import lru_cache

X = tuple(range(16))
edges = tuple(combinations(X, 2))
def mul(a,b):
    return tuple(b[i] for i in a)
def inv(a):
    v = [0]*16
    for i,j in enumerate(a):
        v[j] = i
    return tuple(v)
def cycles(a):
    seen, out = set(), []
    for i in X:
        if i not in seen:
            c, j = [], i
            while j not in seen:
                c.append(j)
                seen.add(j)
                j = a[j]
            out.append(tuple(c))
    return sorted(out, key=lambda c:(len(c),c))
def shape(a):
    return tuple(map(len,cycles(a)))
def parity(a):
    return len(cycles(a)) % 2
def edge(a,e):
    return tuple(sorted((a[e[0]],a[e[1]])))
def canon(a):
    # Unique representative of aH: normalize the first affine frame.
    o = a[0]
    tab = {0:0}
    for y in a[1:]:
        v = y^o
        if v not in tab:
            k = len(tab)
            tab.update({u^v:j+k for u,j in tab.items()})
            if len(tab)==16:
                break
    return tuple(tab[y^o] for y in a)

ell = [tuple((i+k)%13 if i<13 else i for i in X) for k in range(13)]
@lru_cache(maxsize=24000)
def reduce_L(a):
    return min((canon(mul(l,a)),k) for k,l in enumerate(ell))
gens = [tuple(i^b for i in X) for b in (1,2,4,8)] + [
    tuple(i ^ (((i>>u)&1)<<v) for i in X)
    for u in range(4) for v in range(4) if u!=v]
gi = list(map(inv,gens))
types = {(1,1,7,7),(2,14)}
hrep, marked = defaultdict(list), set()
for b in permutations(range(1,16),4):
    span=[0]
    for v in b:
        if v in span:
            break
        span += [s^v for s in span]
    else:
        for o in X:
            h = tuple(i^o for i in span)
            if h in marked:
                continue
            sh = shape(h)
            if sh not in types:
                continue
            hrep[sh].append(h)
            Q = [h]
            marked.add(h)
            for x in Q:
                for g,j in zip(gens,gi):
                    y=mul(mul(j,x),g)
                    if y not in marked:
                        marked.add(y)
                        Q.append(y)

# Return all e carrying cycles of x to cycles of h, so x e = e h.
def intertwiners(x,h):
    C,D=cycles(x),cycles(h)
    for dd in permutations(D):
        if tuple(map(len,dd))!=tuple(map(len,C)):
            continue
        for offsets in product(*(range(len(d)) for d in dd)):
            e=[-1]*16
            for c,d,z in zip(C,dd,offsets):
                for i,u in enumerate(c):
                    e[u]=d[(i+z)%len(d)]
            yield tuple(e)
fixed={}
for sh,hs in hrep.items():
    base=hs[0]
    cosets={canon(e) for h in hs for e in intertwiners(base,h)}
    assert all(canon(mul(base,e))==e for e in cosets)
    fixed[sh]=(base,cosets)
    print("shape, affine classes, fixed cosets:",sh,len(hs),len(cosets))

T=[tuple(b if i==a else a if i==b else i for i in X) for a,b in edges]
W=sorted({mul(s,t) for s in T for t in T if s!=t})
bad=defaultdict(set)
witness={}
inc=Counter()
for k in range(1,13):
    for w in W:
        x=mul(ell[-k],w)
        sh=shape(x)
        if sh not in fixed:
            continue
        f, = [e for e in edges if edge(x,e)==e]
        base,cosets=fixed[sh]
        j=next(intertwiners(x,base))
        for b in cosets:
            a=canon(mul(j,b))
            if parity(a):
                continue
            assert canon(mul(x,a))==a
            z,r=reduce_L(a)
            label=edge(ell[-r],f)
            if label not in bad[z]:
                # Transform the conflict to the canonical orbit representative.
                v=mul(mul(ell[r],w),ell[-r])
                assert canon(mul(v,z))==canon(mul(ell[k],z))
                assert edge(mul(ell[-k],v),label)==label
                witness[z,label]=(k,v)
            bad[z].add(label)
            inc[k]+=1
print("even incidences by exponent:", sorted(inc.items()))
hist=Counter(map(len,bad.values()))
print("exact reduced even-orbit histogram (#forbidden edges, #variables):",
      [(0,2494800-len(bad)),*sorted(hist.items())])
print("distinct forbidden variable-label pairs:",sum(map(len,bad.values())))
z=min(bad,key=lambda a:(-len(bad[a]),a))
print("most restricted representative:",z,"forbidden:",sorted(bad[z]))
label=min(bad[z])
k,w=witness[z,label]
# Choose e in zH mapping the forbidden label to {0,1}, and f=w e.
i,j=edge(z,label)
basis=[i^j]
span={0,i^j}
for v in (1,2,4,8):
    if v not in span:
        basis.append(v)
        span |= {u^v for u in span}
vals=[i]
for v in basis:
    vals += [u^v for u in vals]
e=mul(z,inv(tuple(vals)))
f=mul(w,e)
s,t=next((s,t) for s in T for t in T if mul(t,s)==w)
target=mul(s,e)
assert target==mul(t,f) and e!=f and edge(e,label)==(0,1)
assert edge(f,edge(ell[-k],label))==(0,1)
assert canon(f)==canon(mul(ell[k],z))
print("rejected label and exponent:",label,k)
print("double-cover certificate e,f,s,t,target:",e,f,s,t,target)
```
