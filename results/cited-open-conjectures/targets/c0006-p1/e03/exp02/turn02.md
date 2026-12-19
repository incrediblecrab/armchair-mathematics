```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import networkx as nx
import numpy as np

I = range(5)
Z = (0,)*5
absent = -2  # -1 means present but with no cycle neighbour

def adjprod(v):
    return sum(v[i]*v[(i+1)%5] for i in I)

def dihedral_min(p):
    return min(tuple(p[(j+s*i)%5] for i in I) for s in (-1,1) for j in I)

def sizes(n):
    for cuts in combinations(range(1,n),4):
        t = (0,)+cuts+(n,)
        p = tuple(b-a for a,b in zip(t,t[1:]))
        if all(p[i]+p[(i+2)%5] <= 8 for i in I) and dihedral_min(p)==p:
            yield p

def marks(p,f,loss_cap):
    if f==absent:
        return [(Z,0,0)]
    ranges = []
    for i in I:
        if f>=0 and (i-f)%5 in (1,4):
            ranges.append((0,))
        else:
            mandatory = int(f==i)
            ranges.append(range(mandatory,mandatory+p[i]))
    return [(v,sum(v),adjprod(v)) for v in product(*ranges)
            if sum(v)<=8 and adjprod(v)<=loss_cap]

def graph(p,f,g,a,b,q,xy):
    types, masks = [], []
    for i in I:
        counts = [p[i]-a[i]-b[i]+q[i], a[i]-q[i], b[i]-q[i], q[i]]
        cyclemask = int(f==i)+2*int(g==i)
        counts[cyclemask] -= 1
        assert min(counts)>=0
        masks += [cyclemask]+[s for s in range(4) for _ in range(counts[s])]
        types += [i]*p[i]
    n = len(types)
    R = [0]*20
    for u,v in combinations(range(20),2):
        if v<n:
            red = (types[u]-types[v])%5 in (1,4) and not (masks[u]&masks[v])
        elif u<n:
            red = masks[u] & (1<<(v-n))
        else:
            red = xy
        if red:
            R[u] |= 1<<v
            R[v] |= 1<<u
    return R

def independent(R,S,k):
    if k==0:
        return True
    while S.bit_count()>=k:
        bit = S & -S
        S ^= bit
        if independent(R,S & ~R[bit.bit_length()-1],k-1):
            return True
    return False

def quotient(R):
    groups = {}
    for i,r in enumerate(R):
        groups.setdefault(r,[]).append(i)
    V = list(groups.values())
    H = nx.Graph()
    H.add_nodes_from((i,{"weight":len(v)}) for i,v in enumerate(V))
    H.add_edges_from((i,j) for i,j in combinations(range(len(V)),2)
                     if (R[V[i][0]]>>V[j][0])&1)
    return H

for e in range(3):
    accepted, classes = Counter(), {}
    for p in sizes(20-e):
        base = adjprod(p)
        if base+8*e<78:
            continue
        options = {f:marks(p,f,base+8*e-78) for f in range(-2,5)}
        footprints = ([(absent,absent)] if e==0 else
                      [(f,absent) for f in range(-1,5)] if e==1 else
                      combinations_with_replacement(range(-1,5),2))
        for f,g in footprints:
            if any(p[i-1]+p[(i+1)%5]+(f==i)+(g==i)>8 for i in I):
                continue
            for (a,sa,la),(b,sb,lb) in product(options[f],options[g]):
                if f==g and a>b:
                    continue
                if base+sa+sb+int(e==2)-max(la,lb)<78:
                    continue
                bounds = []
                for i in I:
                    x,y = int(f==i),int(g==i)
                    l = x*y+max(0,a[i]-x+b[i]-y-(p[i]-1))
                    h = x*y+min(a[i]-x,b[i]-y)
                    bounds.append(range(l,h+1))
                for q in product(*bounds):
                    for xy in ((0,1) if e==2 and not any(q) else (0,)):
                        if max(sa,sb)+xy>8:
                            continue
                        m = base+sa+sb+xy-la-lb+adjprod(q)
                        if m<78:
                            continue
                        R = graph(p,f,g,a,b,q,xy)
                        assert sum(r.bit_count() for r in R)==2*m
                        if max(r.bit_count() for r in R)>8 or independent(R,(1<<20)-1,9):
                            continue
                        maximal = True
                        for i,j in combinations(range(20),2):
                            if R[i]>>j&1:
                                assert not (R[i]&R[j])
                            elif not (R[i]&R[j]):
                                maximal = False
                        key = (m,maximal)
                        accepted[key] += 1
                        H = quotient(R)
                        reps = classes.setdefault(key,[])
                        if not any(nx.is_isomorphic(H,J,node_match=lambda a,b:a==b)
                                   for J in reps):
                            reps.append(H)
    print("exceptions",e,"(red edges, globally maximal): parameter counts",
          sorted(accepted.items()),"unlabelled graph counts",
          sorted((k,len(v)) for k,v in classes.items()),flush=True)

# Independent order check: only test paths on three consecutive BLUE types.
# Enumerate the 12-rank orders by choosing the four ranks of each end type.
U = set(range(12))
P = np.array(list(combinations(range(12),9)))[:,[0,8,1,7,2,6,3,5,4]]
good = []
for left in combinations(range(12),4):
    words = []
    for right in combinations(sorted(U-set(left)),4):
        w = [1]*12
        for i in left: w[i]=0
        for i in right: w[i]=2
        words.append(w)
    w = np.asarray(words,dtype=np.int8)
    bad = (np.abs(np.diff(w[:,P],axis=2))!=2).all(axis=2).any(axis=1)
    good.extend(map(tuple,w[~bad].tolist()))
prefix = {w[:d] for w in good for d in range(13)}
print("AP9-free three-type orders:",len(good),"distinct prefixes:",len(prefix),flush=True)

# Start from an empty word, with NO symmetry breaking, and only prune
# if a three-type projection cannot extend to any of the 1196 good orders.
layers = [1]+[0]*20
complete = []
def extend(w,projections):
    if len(w)==20:
        complete.append(w)
        return
    for a in I:
        pp = list(projections)
        for k in range(3):
            j = (a-k)%5
            pp[j] += (k,)
            if pp[j] not in prefix:
                break
        else:
            layers[len(w)+1] += 1
            extend(w+(a,),pp)
extend((),[()]*5)
print("prefix counts using only three-type projections, no order symmetry:",layers)
print("complete orders before testing any four/five-type paths:",len(complete))
if complete:
    P20 = np.array(list(combinations(range(20),9)))[:,[0,8,1,7,2,6,3,5,4]]
    best = None
    for w in complete:
        d = np.diff(np.asarray(w,dtype=np.int8)[P20],axis=1)%5
        paths = int(((d!=2)&(d!=3)).all(axis=1).sum())
        if best is None or paths<best[0]:
            best = (paths,w)
        if paths==0:
            red = lambda i,j: (w[i]-w[j])%5 in (2,3)
            triangles = sum(red(i,j) and red(j,k) and red(i,k)
                            for i,j,k in combinations(range(20),3))
            print("WITNESS: ordered word:",w,"red iff types differ by +/-2 mod 5",
                  "triangle / AP9 counts:",triangles,paths,flush=True)
            break
    print("best direct AP9 count / word:",best)
```
