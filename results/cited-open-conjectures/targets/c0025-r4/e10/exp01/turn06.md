```python
import numpy as np
from itertools import combinations
from math import prod
from fractions import Fraction
from sympy.combinatorics import Permutation, PermutationGroup

n, N = 2058, 4030387200
v = np.arange(256,dtype=np.uint16)
x = [(v>>(2*i))&3 for i in range(4)]
m = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]],np.uint16)
s = np.array([sum(m[a,z]<<(2*i) for i,z in enumerate(x)) for a in range(4)],np.uint8)
sq = sum(m[z,z]<<(2*i) for i,z in enumerate(x)).astype(np.uint8)
line = s[1:].min(axis=0)
def lin(g):
    return s[x[0],g[0]]^s[x[1],g[1]]^s[x[2],g[2]]^s[x[3],g[3]]
def pts(vs):
    return tuple(sorted({int(line[a]) for a in vs if a}))
bases = [(pts(range(1,16)),pts(range(16,256,16))),
         pts(np.flatnonzero(m[x[0],x[1]]==m[x[2],x[3]])),
         (1,)+pts([a^(b<<4) for a in range(4) for b in range(4)]),
         tuple(a for a in range(1,256) if not a&170)]
def act(t,a,k):
    if k==0: return tuple(sorted(tuple(sorted(int(line[t[b]]) for b in c)) for c in a))
    if k==1: return tuple(sorted(int(line[t[b]]) for b in a))
    if k==2: return (int(line[t[a[0]]]),)+tuple(sorted(int(line[t[b]]) for b in a[1:]))
    return tuple(sorted(int(t[b]) for b in a))
hg = [lin(g) for g in ([103,147,37,183],[166,238,91,97],[174,141,94,33])]+[sq]
obs, ix, off = [], [], [1]
for k,b in enumerate(bases):
    o,j = [b],{b:0}
    for a in o:
        for t in hg:
            c=act(t,a,k)
            if c not in j: j[c]=len(o); o.append(c)
    obs.append(o); ix.append(j); off.append(off[-1]+len(o))
def lift(t):
    return np.array([0]+[off[k]+ix[k][act(t,a,k)] for k,o in enumerate(obs) for a in o],np.uint16)
H = [lift(t) for t in hg]
kg = [lin(g) for g in ([1,5,16,64],[1,6,16,64],[5,4,16,64],[9,4,16,64],[16,64,1,4])]+[sq]
p = ((sq&15)|(v&240)).astype(np.uint8)
K, T = [lift(g) for g in kg], [lift(p[g[p]]) for g in kg]
flip = np.full(n,n,np.uint16)
targets = iter([1,0,1651,683,1950,158,501,1082,64,272,1164,604,4])
for a in range(n):
    if flip[a]!=n: continue
    flip[a]=next(targets); orbit=[a]
    for b in orbit:
        for g,t in zip(K,T):
            c,y = g[b],t[flip[b]]
            if flip[c]==n: flip[c]=y; orbit.append(c)
            assert flip[c]==y
assert next(targets,None) is None and np.array_equal(flip[flip],np.arange(n))
def group(gs):
    return PermutationGroup([Permutation(g.tolist()) for g in gs])
def chain(name,G):
    G.schreier_sims()
    lengths=list(map(len,G.basic_orbits))
    assert prod(lengths)==G.order()
    print(name,"base",G.base,"orbit lengths",lengths,"order",G.order(),
          "transitive",G.is_transitive(),flush=True)
    return G.order()
assert chain("H",group(H))==1958400
# Two perfect subgroups, Sp4(4) and its conjugate, suffice if their
# generated group has order N and contains the full proposed stabilizer.
P = group(H[:3]+[flip[g[flip]] for g in H[:3]])
z = chain("<Sp4(4),Sp4(4)^flip>",P)
print("Contains H and flip?",[P.contains(Permutation(g.tolist())) for g in H+[flip]],flush=True)
if z==N and all(P.contains(Permutation(g.tolist())) for g in H):
    assert P.is_transitive() and z//n==group(H).order()
    subdegrees=[len(o) for o in obs]
    print("Nontrivial proper block sizes compatible with H-orbits:",
          [b for i in range(1,4) for ss in combinations(subdegrees,i)
           if n%(b:=1+sum(ss))==0])
    # Each row is an H-class, not an ambient class. The four entries
    # after its size are the fixed counts on the four constructed orbits.
    rows=[
      (1,136,136,425,1360),(255,16,32,25,80),(255,32,16,25,80),
      (1360,16,16,45,76),(3825,8,8,9,16),(5440,1,10,20,10),(5440,10,1,20,10),
      (20400,0,4,9,0),(20400,4,0,9,0),(30600,0,0,1,0),(30600,4,4,1,8),
      (61200,4,4,5,4),(6528,1,6,0,0),(6528,6,1,0,0),(39168,1,1,0,5),
      (54400,1,4,0,4),(54400,4,1,0,4),(81600,1,2,4,2),(81600,2,1,4,2),
      (122400,0,0,1,0),(122400,0,0,1,0),(97920,1,2,0,0),(97920,2,1,0,0),
      (195840,1,1,0,1),(163200,0,1,0,0),(163200,1,0,0,0),
      (130560,0,1,0,0),(130560,1,0,0,0),(115200,0,0,0,0),(115200,0,0,0,0)]
    D=N-n*sum(Fraction(r[0],1+sum(r[1:])) for r in rows)
    print("Stabilizer histogram result [D,delta,margin]:",D,D/N,325*D-89*N,flush=True)
else:
    G=group(H+[flip])
    chain("<H,flip>",G)
```
