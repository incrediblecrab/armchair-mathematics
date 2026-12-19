```python
from itertools import combinations, product
from collections import defaultdict
import numpy as np

# At d=2 each point has a pair of 2-vector coordinates. The six bits
# mean: no agreement, agreement on slope 0,1,2,3, or all four agree.
V = np.array(list(product(range(3), repeat=2)), dtype=np.int16)
U, W = np.repeat(V, 9, axis=0), np.tile(V, (9, 1))
P = np.stack((U, (U+W)%3, (U+2*W)%3, W), axis=1)
eq = (P[:, None] == P[None, :]).all(axis=-1)
cnt = eq.sum(axis=-1)
S = np.where(cnt == 4, 5, np.where(cnt == 0, 0, 1+eq.argmax(axis=-1))).astype('uint8')
pairs = list(combinations(range(4), 2))
matchings = [(0,5), (1,4), (2,3)]
def rule(m,i,j):
    t = (i+j)%4
    return (m & 33) | sum(((m >> (1+(s-t)%4)) & 1) << (1+s) for s in range(4))

# Normalize the first point by translation. Enumerate every four-bank
# signature tuple, then test all three ways to split it into two edges.
T = np.empty((81,81,81,6), dtype=np.uint8)
T[...,0] = S[0,:,None,None]
T[...,1] = S[0,None,:,None]
T[...,2] = S[0,None,None,:]
T[...,3] = S[:,:,None]
T[...,4] = S[:,None,:]
T[...,5] = S[None,:,:]
packed = (T.astype(np.int32) * (8**np.arange(6,dtype=np.int32))).sum(axis=-1)
uniq, ix = np.unique(packed,return_index=True)
types = ((uniq[:,None] >> (3*np.arange(6))) & 7).astype('uint8')
def hub_witness(ms):
    yes = ((np.array(ms,dtype=np.int16) >> types) & 1)
    two = yes.sum(axis=1) == 2
    for a,b in matchings:
        w = np.flatnonzero(two & yes[:,a].astype(bool) & yes[:,b].astype(bool))
        if w.size:
            points = (0, *map(int,np.unravel_index(ix[w[0]],(81,81,81))))
            i,j = pairs[a]
            k,l = pairs[b]
            return (4+81*i+points[i],4+81*j+points[j],j,k,
                    4+81*k+points[k],4+81*l+points[l])
    return None

def bits(x):
    while x:
        v = x & -x
        yield v.bit_length()-1
        x ^= v

def graph(ms, clique):
    n = 328
    adj = [0]*n
    reps = []
    def add(a,b):
        adj[a] |= 1<<b
        adj[b] |= 1<<a
    for i,j in pairs:
        add(i,j)
        reps.append((i,j))
    for i in range(4):
        base = 4+81*i
        reps.append((i,base))
        for x in range(81):
            add(i,base+x)
        if clique:
            for x,y in combinations(range(base,base+81),2):
                add(x,y)
            for s in set(map(int,S[0]))-{5}:
                reps.append((base,base+int(np.flatnonzero(S[0]==s)[0])))
    for (i,j),m in zip(pairs,ms):
        a,b = 4+81*i,4+81*j
        for x,y in zip(*np.nonzero((m >> S)&1)):
            add(a+int(x),b+int(y))
        for s in range(6):
            if (m>>s)&1:
                reps.append((a,b+int(np.flatnonzero(S[0]==s)[0])))
    return adj,reps

# Full induced-P6 test, not just paths through hubs. Translation and
# simultaneous GL(2,3) on u and v are transitive on each central-edge
# type above: a difference has rank 0, a specified rank-1 slope, or rank 2.
def p6(adj,reps):
    for c,d in reps:
        L = adj[c] & ~adj[d] & ~(1<<d)
        R = adj[d] & ~adj[c] & ~(1<<c)
        outside = ~(adj[c] | adj[d])
        for b in bits(L):
            A0 = adj[b] & outside
            if not A0: continue
            for e in bits(R & ~adj[b]):
                A = A0 & ~adj[e]
                F = adj[e] & outside & ~adj[b]
                if not A or not F: continue
                for a in bits(A):
                    fs = F & ~adj[a]
                    if fs:
                        return (a,b,c,d,e,next(bits(fs)))
    return None

def certify_path(adj,path):
    assert len(set(path)) == 6 and all(
        ((adj[path[i]] >> path[j]) & 1) == (j == i+1)
        for i,j in combinations(range(6),2))

# From three distinct hubs every initially safe robber is in the omitted
# bank; translate it to point 0. Seek a legal simultaneous move whose
# closed neighborhoods cover *every* legal robber reply, including pass.
def quick_cops(adj):
    cl = [x | 1<<i for i,x in enumerate(adj)]
    for i in range(4):
        r = 4+81*i
        target = cl[r]
        opts = []
        for j in range(4):
            if i==j: continue
            bymask = {cl[x] & target:x for x in bits(cl[j])}
            maximal = []
            for v in sorted(bymask,key=int.bit_count,reverse=True):
                if not any((v & w)==v for w in maximal):
                    maximal.append(v)
            opts.append([(v,bymask[v]) for v in maximal])
        for (a,x),(b,y) in product(opts[0],opts[1]):
            left = target & ~(a|b)
            for c,z in opts[2]:
                if not (left & ~c):
                    return i,(x,y,z)
    return None

print("distinct four-bank signature tuples",len(types))
survive = []
for m in range(64):
    ms = [rule(m,i,j) for i,j in pairs]
    path = hub_witness(ms)
    if path is None:
        survive.append(m)
    elif m==34:  # seed = the distinguished single slope plus all-agreement
        adj,_ = graph(ms,False)
        certify_path(adj,path)
        print("seed masks by bank pair",ms,"verified hub P6",path)
print("hub-filter survivors among 64 cyclic templates",survive,flush=True)
for clique in (False,True):
    results = defaultdict(list)
    proofs = {}
    for m in survive:
        ms = [rule(m,i,j) for i,j in pairs]
        adj,reps = graph(ms,clique)
        path = p6(adj,reps)
        if path:
            certify_path(adj,path)
            results['other P6'].append(m)
            proofs.setdefault('other P6',(m,path))
        else:
            cert = quick_cops(adj)
            label = 'P6-free, three-cop two-turn win' if cert else 'P6-free, unresolved by two-turn test'
            results[label].append(m)
            proofs.setdefault(label,(m,cert))
    print("bank interiors", "cliques" if clique else "independent",
          dict(results),"examples",proofs,flush=True)
```
