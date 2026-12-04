```python
from itertools import product, permutations
from functools import lru_cache
from collections import Counter
import numpy as np

S = list(product((1,2,3), repeat=6))
L = np.hstack((np.repeat(np.array(S, dtype=np.int8),729,axis=0),
               np.tile(np.array(S, dtype=np.int8),(729,1))))

def signatures(n):
    adj = [[] for _ in range(2*n+2)]
    for i in range(n):
        x,y,u,v = 2*i,2*i+1,2*((i+1)%n),2*((i+1)%n)+1
        for j,(s,t) in enumerate(((x,u),(y,v),(x,y),(y,u),(2*n,x),(2*n+1,y))):
            z = 6*(i%2)+j
            adj[s].append((t,z))
            adj[t].append((s,z))
    sig = set()
    for root in range(len(adj)):
        def visit(s,seen,path):
            for t,z in adj[s]:
                if t==root and len(path)>=2:
                    sig.add(tuple(sorted(path+(z,))))
                elif t>root and t not in seen and len(path)<4:
                    visit(t,seen|{t},path+(z,))
        visit(root,{root},())
    return sig

def good(n):
    g = np.ones(len(L),dtype=bool)
    for indices in signatures(n):
        d = sum(L[:,j] for j in indices)
        g &= (d>5) | (d%2==0)
    return g.reshape(729,729)

g = good(6)
assert np.array_equal(g,good(4))
colors = [i for i in range(32) if i.bit_count()==2]
C = np.array(colors)
rel = np.where(C[:,None]==C,2,np.where((C[:,None]&C)==0,0,1))
allow = (None,rel==0,rel!=0,rel!=2)
J = [int(np.flatnonzero(rel[0]==r)[0]) for r in (2,1,0)]
x,y,u,v = np.indices((10,)*4).reshape(4,-1)
T = np.zeros((3,)*12,dtype=bool)
for j in J:
    T[(rel[x,u],rel[y,v],rel[x,y],rel[y,u],rel[0,x],rel[j,y],
       rel[u,x],rel[v,y],rel[u,v],rel[v,x],rel[0,u],rel[j,v])] = True
for k in range(12):
    dis,one,eq = np.moveaxis(T,k,0)
    T = np.moveaxis(np.stack((dis,one|eq,dis|one)),0,k)
Q = T.reshape(729,729)
todo = np.argwhere(np.triu(g & ~Q,k=1))

# A boundary state is the actual ordered pair of color sets, not its orbit.
# Only the choice of starting state is reduced by the joint hub stabilizer.
def root_reps(j):
    maps = []
    for p in permutations(range(5)):
        f = [sum(1<<p[t] for t in range(5) if c>>t&1) for c in colors]
        if f[0]==colors[0] and f[j]==colors[j]:
            maps.append([colors.index(z) for z in f])
    return [10*i+k for i in range(10) for k in range(10)
            if all(10*i+k<=10*f[i]+f[k] for f in maps)]
reps = {j:root_reps(j) for j in J}

def pack(a):
    return tuple(int.from_bytes(row,'little') for row in
                 np.packbits(a,axis=1,bitorder='little'))

@lru_cache(None)
def sector(j,z):
    a,b,c,d,e,f = S[z]
    ok = (allow[a][x,u] & allow[b][y,v] & allow[c][x,y] &
          allow[d][y,u] & allow[e][0,x] & allow[f][j,y]).reshape(100,100)
    return pack(ok),pack(ok.T)

def step(mask,rows):
    out = 0
    while mask:
        bit = mask & -mask
        out |= rows[bit.bit_length()-1]
        mask ^= bit
    return out

def cycles(a,b):
    found2 = found3 = False
    for j in J:
        A,At = sector(j,a)
        B,Bt = sector(j,b)
        for s in reps[j]:
            F = step(A[s],B)       # one period forward from s
            if not F:
                continue
            R = step(Bt[s],At)     # one period backward from s
            if not R:
                continue
            two = bool(F & R)
            three = bool(step(F,A) & step(R,Bt))
            if two and three:
                return True,True,True
            found2 |= two
            found3 |= three
    return found2,found3,False

counts = Counter()
examples = {}
for aa,bb in todo:
    a,b = int(aa),int(bb)
    key = cycles(a,b)
    counts[key] += 1
    examples.setdefault(key,[])
    if not key[2] and len(examples[key])<8:
        examples[key].append((S[a],S[b]))
print("eligible nonconstant period-two necklaces:",int(np.triu(g,k=1).sum()))
print("coloring on one-period quotient:",int(np.triu(g & Q,k=1).sum()))
print("remaining counts (m=2 colorable, m=3 colorable, common rooted 2- and 3-walks):")
for key,n in sorted(counts.items()):
    print(key,n,examples[key])
print("A common root and common hub colors allow concatenation: every m>=2 is 2i+3j.")
```
