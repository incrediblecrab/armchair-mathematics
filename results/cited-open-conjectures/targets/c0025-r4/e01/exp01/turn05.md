```python
from fractions import Fraction as F
from math import prod, gcd, lcm
from collections import Counter
from itertools import combinations, islice
from functools import lru_cache
from time import monotonic

# Fischer tower. Structural inputs: the standard ATLAS rank-three suborbits,
# C_Fi22(13A)=13, and the triality subgroup G2(3) in O8+(3):3.
su = 2**15 * prod(2**i-(-1)**i for i in range(1,7))
f22 = 3510 * 2 * (su//3)
f23 = 31671 * 2 * f22
f24 = 306936 * f23
o7 = 3**9 * prod(3**(2*i)-1 for i in (1,2,3))//2
o8 = 3**12 * (3**4-1) * prod(3**(2*i)-1 for i in (1,2,3))//4
assert 1+3510+2*(f22//o7)==31671 and f22//o7==14080
assert 1+31671+f23//(3*o8)==306936 and f23//(3*o8)==275264
assert (3**6*(3**6-1)*(3**2-1))%13==0  # |G2(3)|
assert (2*su)%13 and f22%169 and f23%169

# The order-13 centralizer in O7 lies inside that in Fi22, so also has
# order 13. Sylow's congruence now determines both normalizer orders.
def norm13(order):
    poss = [13*d for d in range(1,13) if 12%d==0 and order%(13*d)==0
            and (order//(13*d))%13==1]
    assert len(poss)==1
    return poss[0]
n22, n7 = norm13(f22), norm13(o7)
assert n22==n7==78
blocks = n22//n7
# An order-13 lift in 2.Fi22 fixes no commuting neighbors in Fi23
# and fixes both points of its unique fixed noncommuting pair.
points = 1+2*blocks
assert points==3
# The three fixed transpositions form a line and generate S3, transitive
# on that line. Its action accounts for the index of the point
# stabilizer in BOTH the centralizer and normalizer of the 13-subgroup.
c23, n23 = points*2*13, points*2*n22
assert c23==13*6 and n23==468
# C_Fi23(P)=P x S3. There are exactly 24 elements of order 39
# over each P, with centralizer 39, and a unique cyclic subgroup of
# order 39 over P. Hence all these cyclic subgroups are conjugate.
mass39 = F((f23//n23)*12*2, f23)
assert mass39==F(2,39)
print("Fi22 omitted 13A and 13B, size each",f22//13)
print("Fi23 omitted 39A and 39B, size each",f23//39)
print("Fi23 normalizer and centralizer orders at 13:",n23,c23)

# In a Fischer action write k,b for the numbers of fixed commuting
# and noncommuting neighbors of a base point. Delta=E_H[(k+b)/(1+k+b)].
# E_H[k/(1+k)] is E_point-stabilizer[1/(1+fix)] for the previous
# rank-three action; Jensen gives >=1/4. On k=0,b>=2 add at least 2/3.
# Fi23: use the odd lifts of order-13 elements. Fi24': use order 39
# in Fi23; the noncommuting stabilizer O8+(3):3 contains such an
# element because a triality automorphism centralizes G2(3).
for name,order,lb in [
    ("Fi22", f22, F(3927417392599,11803240088640)),
    ("Fi23", f23, F(1,4)+F(2,3)*F(12,2*n22)),
    ("Fi24'",f24, F(1,4)+F(2,3)*mass39)]:
    minD = -(-lb.numerator*order//lb.denominator)
    print(name,"order",order,"delta >=",lb,"excess >=",lb-F(89,325),
          "325D-89|G| >=",325*minD-89*order,flush=True)

# Recover the individual omitted HS classes without a character library.
# Labels below are images of a printed base under a class representative.
import numpy as np
from random import Random
from sympy.combinatorics import Permutation, PermutationGroup
a = Permutation(list(range(1,23))+[0])
b = Permutation([[i-1 for i in c] for c in
    [(3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)]],size=23)
H = PermutationGroup(a,b).stabilizer(22)
assert H.order()==443520
tri = {0,1,2}
orb = [o for o in H.pointwise_stabilizer(sorted(tri)).orbits() if len(o)==3]
assert len(orb)==1
blocks = sorted(tuple(sorted(t)) for t in H.orbit(tuple(sorted(tri|orb[0])),action="sets"))
assert len(blocks)==77
lookup = np.full((22,22,22),255,dtype=np.uint8)
from itertools import permutations
for i,B in enumerate(blocks):
    for t in permutations(B,3): lookup[t]=23+i
B = np.array(blocks,dtype=int)
def extend(batch):
    p = np.asarray(batch,dtype=np.uint8)[:,:22]
    out = np.empty((len(p),100),dtype=np.uint8)
    out[:,0]=0
    out[:,1:23]=p+1
    out[:,23:]=lookup[p[:,B[:,0]],p[:,B[:,1]],p[:,B[:,2]]]
    return out

neigh = [set() for _ in range(100)]
def edge(i,j):
    neigh[i].add(j)
    neigh[j].add(i)
for i in range(1,23): edge(0,i)
for j,U in enumerate(blocks):
    for i in U: edge(1+i,23+j)
    for k in range(j):
        if set(U).isdisjoint(blocks[k]): edge(23+j,23+k)
assert all(len(N)==22 for N in neigh)
def iso(left,right):
    while True:
        colors = {}
        def step(v):
            out = []
            for i,N in enumerate(neigh):
                key = v[i],tuple(sorted(v[j] for j in N))
                out.append(colors.setdefault(key,len(colors)))
            return out
        x,y = step(left),step(right)
        if Counter(x)!=Counter(y): return None
        if len(set(left))==len(colors): break
        left,right=x,y
    if len(colors)==100: return [y.index(c) for c in x]
    n,c = min((n,c) for c,n in Counter(x).items() if n>1)
    i = x.index(c)
    for j in range(100):
        if y[j]!=c: continue
        u,v=x.copy(),y.copy()
        u[i]=v[j]=len(colors)
        t=iso(u,v)
        if t is not None: return t
left,right=[0]*100,[0]*100
left[0]=right[1]=1
t=np.array(iso(left,right),dtype=np.uint8)
assert t[0]==1 and all({int(t[j]) for j in N}==neigh[t[i]] for i,N in enumerate(neigh))
gens = list(extend([g.array_form for g in H.generators]))
# HS is normal in Aut(the HS graph), so these conjugates are in HS.
gens += [t[g[np.argsort(t)]] for g in gens]
I=np.arange(100,dtype=np.uint8)
trans={0:I}
queue=[0]
for i in queue:
    for s in gens:
        j=int(s[i])
        if j not in trans:
            trans[j]=s[trans[i]]
            queue.append(j)
assert len(trans)==100
T=[trans[i] for i in range(100)]
invT=np.argsort(np.asarray(T),axis=1)
base=[0]+[1+i for i in H.base]
print("HS graph labeling: root 0, points 1..22, blocks 23..99; base",base,flush=True)
mat=np.empty((443520,100),dtype=np.uint8)
it=H.generate_schreier_sims(af=True)
pos=0
while batch:=list(islice(it,2048)):
    mat[pos:pos+len(batch)]=extend(batch)
    pos+=len(batch)
assert pos==len(mat)

@lru_cache(maxsize=12)
def buckets(z):
    col=mat[:,z]
    ix=np.argsort(col,kind="stable").astype(np.int32)
    return np.split(ix,np.bincount(col,minlength=100).cumsum()[:-1])
def conjugators(p,q,one):
    # Every r in HS is uniquely T[v]*h. Check rp=qr on a base.
    tot=0
    groups=buckets(int(p[0]))
    for v,tv in enumerate(T):
        ix=groups[invT[v,q[v]]]
        for x in base[1:]:
            if not len(ix): break
            ix=ix[tv[mat[ix,p[x]]]==q[tv[mat[ix,x]]]]
        tot+=len(ix)
        if one and tot: break
    return tot
def shape(p):
    seen=set()
    out=[]
    for i in range(100):
        if i not in seen:
            n=0
            while i not in seen:
                seen.add(i)
                i=int(p[i])
                n+=1
            out.append(n)
    return tuple(sorted(Counter(out).items()))
def powp(p,n):
    r=I
    while n:
        if n&1: r=p[r]
        p=p[p]
        n//=2
    return r
target=22562694
order=44352000
classes={}
mass=0
rng=Random(4711)
def add(p,sig):
    global mass
    old=classes.setdefault(sig,[])
    if any(conjugators(q,p,True) for q in old): return False
    c=conjugators(p,p,False)
    assert c and order%c==0
    old.append(p)
    mass+=order//c
    print("HS omitted rep",p[base].tolist(),"cycles",sig,
          "centralizer",c,"size",order//c,"cumulative",mass,flush=True)
    assert mass<=target
    return True
start=monotonic()
for trial in range(20000):
    p=T[rng.randrange(100)][mat[rng.randrange(443520)]]
    if np.any(p==I): continue
    sig=shape(p)
    n=lcm(*(k for k,m in sig))
    for j in [1]+[x for x in range(2,n) if n%x==0]:
        q=p if j==1 else powp(p,j)
        if j>1 and np.any(q==I): continue
        s=sig if j==1 else shape(q)
        if add(q,s):
            for u in range(2,n//j):
                if gcd(u,n//j)==1: add(powp(q,u),s)
    if mass==target or monotonic()-start>200: break
print("HS omitted ordinary classes",sum(map(len,classes.values())),
      "certified size sum",mass,"remaining",target-mass,flush=True)
```
