```python
import numpy as np
from itertools import product
from math import prod
from collections import defaultdict
from fractions import Fraction
from sympy.combinatorics import Permutation, PermutationGroup

n, N, target = 2058, 4030387200, 2380108800
I = np.arange(n, dtype=np.uint16)
v = np.arange(256, dtype=np.uint16)
x = [(v >> (2*i)) & 3 for i in range(4)]
m = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], np.uint16)
sc = np.array([sum(m[a,z] << (2*i) for i,z in enumerate(x)) for a in range(4)], np.uint8)
sq = sum(m[z,z] << (2*i) for i,z in enumerate(x)).astype(np.uint8)
line = sc[1:].min(axis=0)
def lin(g):
    return sc[x[0],g[0]] ^ sc[x[1],g[1]] ^ sc[x[2],g[2]] ^ sc[x[3],g[3]]
def pts(vs):
    return tuple(sorted({int(line[a]) for a in vs if a}))
bases = [(pts(range(1,16)),pts(range(16,256,16))),
         pts(np.flatnonzero(m[x[0],x[1]] == m[x[2],x[3]])),
         (1,)+pts([a^(b<<4) for a in range(4) for b in range(4)]),
         tuple(a for a in range(1,256) if not a&170)]
def act(t,a,k):
    if k==0: return tuple(sorted(tuple(sorted(int(line[t[b]]) for b in c)) for c in a))
    if k==1: return tuple(sorted(int(line[t[b]]) for b in a))
    if k==2: return (int(line[t[a[0]]]),)+tuple(sorted(int(line[t[b]]) for b in a[1:]))
    return tuple(sorted(int(t[b]) for b in a))
hg = [lin(g) for g in ([103,147,37,183],[166,238,91,97],[174,141,94,33])] + [sq]
obs, ix, off = [], [], [1]
for k,b in enumerate(bases):
    o,j = [b],{b:0}
    for a in o:
        for t in hg:
            c=act(t,a,k)
            if c not in j: j[c]=len(o); o.append(c)
    obs.append(o); ix.append(j); off.append(off[-1]+len(o))
def lift(t):
    return np.array([0]+[off[k]+ix[k][act(t,a,k)] for k,o in enumerate(obs) for a in o], np.uint16)
H = [lift(t) for t in hg]
kg = [lin(g) for g in ([1,5,16,64],[1,6,16,64],[5,4,16,64],[9,4,16,64],[16,64,1,4])] + [sq]
p = ((sq&15)|(v&240)).astype(np.uint8)
K,T = [lift(g) for g in kg],[lift(p[g[p]]) for g in kg]
flip = np.full(n,n,np.uint16)
tar = iter([1,0,1651,683,1950,158,501,1082,64,272,1164,604,4])
for a in range(n):
    if flip[a]!=n: continue
    flip[a]=next(tar); o=[a]
    for b in o:
        for g,t in zip(K,T):
            c,y=g[b],t[flip[b]]
            if flip[c]==n: flip[c]=y; o.append(c)
            assert flip[c]==y
assert np.array_equal(flip[flip],I)
G = H + [flip[g[flip]] for g in H[:3]]
def pg(gs):
    return PermutationGroup([Permutation(g.tolist()) for g in gs])
hh=pg(H); hh.schreier_sims()
B=np.array(hh.base)
assert B.tolist()==[1,2,3,4,5]
tr=[np.array([t[k].array_form for k in sorted(t)],np.uint16) for t in hh.basic_transversals]
assert prod(map(len,tr))*n==int(pg(G).order())==N
def hcols(cols):
    z=np.asarray(cols,dtype=np.uint16).reshape(1,-1)
    for t in tr[::-1]: z=t[:,z].reshape(-1,z.shape[-1])
    return z
hB=hcols(B)
U=np.empty((n,n),np.uint16); U[0]=I
o=[0]; seen={0}
for a in o:
    for g in G:
        b=int(g[a])
        if b not in seen: U[b]=g[U[a]]; seen.add(b); o.append(b)
assert len(o)==n
Ui=np.argsort(U,axis=1).astype(np.uint16)
colors=np.searchsorted(np.array(off),Ui,side="right").astype(np.uint8)

# These invariants can separate classes but are never used to merge them.
def invariant(r,order):
    z=I; code=np.zeros(n,np.uint16)
    for j in range(4):
        z=r[z]
        code=5*code+colors[I,z]
    return (order,np.bincount(code,minlength=625).astype(np.uint16).tobytes())

pool=defaultdict(list)
rng=np.random.default_rng(20261208)
words=list(product(range(7),repeat=2))+list(product(range(7),repeat=3))
words.extend(tuple(map(int,rng.integers(7,size=8))) for _ in range(700))
for word in words:
    r=I
    for j in word: r=G[j][r]
    if np.any(r==I): continue
    powers=[I,r]
    while not np.array_equal(powers[-1],I):
        powers.append(r[powers[-1]])
        assert len(powers)<=65
    d=len(powers)-1
    from math import gcd
    for e in range(1,d):
        z=powers[e]
        if np.any(z==I): continue
        key=invariant(z,d//gcd(e,d))
        if len(pool[key])<40 and not any(np.array_equal(z,y) for _,_,y in pool[key]):
            pool[key].append((word,e,z))
print("Distinct proven derangement invariants, by order:",
      [(d,sum(k[0]==d for k in pool)) for d in sorted({k[0] for k in pool})],flush=True)

# Every transporter is uniquely U[b] h. First match images of up to
# four forced points r^i(0); then test z r = s z on the rest of the base.
def make_transporter_counter(r):
    a=0; src=[]
    for j in range(4):
        a=int(r[a])
        if a==0: break
        src.append(a)
    assert src
    def pack(cols):
        k=np.zeros(len(cols),np.uint64)
        for col in cols.T: k=(k<<12)|col
        return k
    k=pack(hcols(src)); ixh=np.argsort(k); sk=k[ixh]
    hrB=hcols(r[B])
    def count(s,first=False):
        y=I; cols=[]
        for _ in src:
            y=s[y]; cols.append(Ui[I,y])
        k=pack(np.stack(cols,axis=1))
        lo=np.searchsorted(sk,k); hi=np.searchsorted(sk,k,side="right")
        number=0
        for b in np.flatnonzero(hi>lo):
            ii=ixh[lo[b]:hi[b]]
            matches=np.all(U[b,hrB[ii]]==s[U[b,hB[ii]]],axis=1)
            if first and np.any(matches): return 1
            number+=int(matches.sum())
        return number
    return count

rows=[]; total=0
for key, bucket in sorted(pool.items(),key=lambda z:z[0][0]):
    pending=bucket.copy()
    while pending:
        word,e,r=pending.pop(0)
        count=make_transporter_counter(r)
        c=count(r)
        assert c>0 and N%c==0
        sz=N//c; total+=sz
        rows.append((key[0],''.join(map(str,word)),e,c,sz))
        print("derangement [order, generator digits applied left-to-right, exponent, centralizer, size]:",
              rows[-1],flush=True)
        assert total<=target
        if total==target: break
        pending=[entry for entry in pending if not count(entry[2],first=True)]
    if total==target: break

positive=[(1,2058),(24990,154),(187425,42),(10495800,18),(55977600,10),
          (13434624,8),(201519360,4),(533120,42),(268692480,2),(335865600,2),
          (5997600,14),(237081600,1),(251899200,2),(237081600,1),(31487400,2)]
assert sum(s*f for s,f in positive)==N
print("Positive-class count and size sum:",len(positive),sum(s for s,_ in positive))
print("Zero-class count, certified size sum, missing mass:",
      len(rows),total,target-total)
if total==target:
    assert total+sum(s for s,_ in positive)==N
    print("Complete class count, D, delta, signed margin:",
          len(rows)+len(positive),total,Fraction(total,N),325*total-89*N)
```
