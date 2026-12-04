```python
from itertools import permutations, combinations, product
from collections import Counter
import math
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

def core_classes(r):
    d,m,q = r+1,8-r,3**r
    p = 3**np.arange(r,dtype=np.int32)
    co = np.arange(q)[:,None]//p%3
    bary = np.column_stack((co,(1-co.sum(1))%3))
    basis = np.append(p,0)
    perm = np.array(list(permutations(range(d))))
    action = (bary[:,perm[:,:r]]@p).T
    ex = np.zeros((d,q,q),np.int16)
    for i in range(d):
        for x in np.flatnonzero(bary[:,i]):
            a = bary[:,i]*bary[x,i]%3
            new = (bary-a[:,None]*bary[x])%3
            new[:,i] = a
            ex[i,x] = new[:,:r]@p
    pos = np.arange(m)
    tab = np.array([[math.comb(t+j,j+1) for t in range(q)] for j in pos])
    def rank(x): return tab[pos,np.sort(x,axis=1)].sum(1)
    n = math.comb(q+m-1,m)
    marked = np.full(n,-1,np.int32)
    reps = []
    for k in range(n):
        if marked[k]>=0: continue
        x = np.empty(m,int)
        for j in reversed(range(m)):
            x[j] = np.searchsorted(tab[j],k,side="right")-1
            k -= tab[j,x[j]]
        marked[rank(action[:,x])] = len(reps)
        reps.append(x)
    edges = []
    for x in reps:
        ii,jj = np.nonzero(bary[x].T)
        maps = ex[ii,x[jj]]
        dest = maps[:,x]
        dest[np.arange(len(ii)),jj] = maps[np.arange(len(ii)),basis[ii]]
        edges.append(marked[rank(dest)])
    src = np.repeat(np.arange(len(reps)),[len(e) for e in edges])
    graph = coo_matrix((np.ones(len(src),np.int8),(src,np.concatenate(edges))),
                       shape=(len(reps),len(reps))).tocsr()
    _,comp = connected_components(graph,directed=False)
    return [tuple(map(int,np.append(basis,reps[i]))) for i in np.unique(comp,return_index=True)[1]]

p = 3**np.arange(5)
v = np.arange(243)[:,None]//p%3
add = (((v[:,None,:]+v[None,:,:])%3)@p).astype(np.int16)
neg = ((-v%3)@p).astype(np.int16)
minus = neg[add]
def layers(s):
    a = np.zeros((len(s)+1,243),bool)
    a[0,0] = True
    for i,x in enumerate(s):
        a[1:i+2] |= a[:i+1,add[neg[x]]]
    return a
def two(s):
    # A ternary zero triple is monochromatic or an affine line.
    cnt = Counter(s)
    types = []
    for x,m in cnt.items():
        if m>=6: return True
        if m>=3: types.append((x,x,x))
    for x,y in combinations(sorted(cnt),2):
        z = int(minus[x,y])
        if z>y and z in cnt: types.append((x,y,z))
    for i,t in enumerate(types):
        for u in types[i:]:
            if all(cnt[x]>=m for x,m in Counter(t+u).items()):
                return True
    return False

def live_ext(c,r):
    s = c*2
    a = layers(s)
    if a[15,0] or two(s): return []
    h = np.flatnonzero(~a[14,neg])
    pair = ~a[13,minus]
    end = ~a[12,minus]
    ans = []
    for x in h[h<=3**r]:
        r1 = r+int(x==3**r)
        yy = h[(x<=h)&(h<=3**r1)&pair[x,h]]
        if not len(yy): continue
        r2 = r1+(yy==3**r1)
        valid = ((yy[:,None]<=h)&(h<=np.power(3,r2)[:,None])&
                 pair[x,h]&pair[yy[:,None],h]&end[add[x,yy][:,None],h])
        iy,iz = np.nonzero(valid)
        for y,z in zip(yy[iy],h[iz]):
            e = tuple(map(int,(x,y,z)))
            if not two(s+e): ans.append(e)
    return ans

stats = Counter()
samples = {}
n21 = 0
for r in range(2,6):
    for c in core_classes(r):
        es = live_ext(c,r)
        if not es: continue
        n21 += len(es)
        print("SEED",r,c,"extensions",len(es),flush=True)
        for e in es:
            # Positive triple capacity at all twelve blocks: one selected
            # extra triple in each of the last three blocks.
            for mask in product((0,1),repeat=3):
                s = c*2 + e + tuple(x for x,b in zip(e,mask) if b)
                key = (12,len(s))
                if not layers(s)[15,0] and not two(s):
                    stats[key] += 1
                    samples.setdefault(key,(c,e,mask))
            # Exactly eleven blocks with positive triple capacity.  The
            # remaining block has 0, 1 or 2 terms, with as yet arbitrary label.
            for x in sorted(set(e)):
                if e.count(x)<2: continue
                y = list(e)
                y.remove(x); y.remove(x)
                for b in (0,1):
                    s = c*2 + (x,x) + tuple(y)*(1+b)
                    key = (11,len(s))
                    if not layers(s)[15,0] and not two(s):
                        stats[key] += 1
                        samples.setdefault(key,(c,(x,y[0]),b))
print("21-test check",n21)
assert n21==504
print("surviving whole-triple presentations (active blocks, triple count):",sorted(stats.items()))
print("first representative per pattern:",sorted(samples.items()))
```
