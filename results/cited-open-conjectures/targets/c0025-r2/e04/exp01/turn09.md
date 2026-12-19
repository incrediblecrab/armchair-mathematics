```python
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod
from random import Random
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Complete the order-sieve cases left near the threshold for Co3.
G = 495766656000
rows = [(1,G,1),(2,190080,1),(2,2903040,1),(3,4536,1),(3,29160,1),
        (3,349920,1),(4,1536,1),(4,23040,1),(5,300,1),(5,1500,1),
        (6,72,1),(6,108,1),(6,216,1),(6,1296,1),(6,4320,1),(7,42,1),
        (8,32,1),(8,192,1),(8,192,1),(9,81,1),(9,162,1),(10,20,1),
        (10,60,1),(11,22,2),(12,36,1),(12,48,1),(12,144,1),(14,14,1),
        (15,15,1),(15,30,1),(18,18,1),(20,20,2),(21,21,1),(22,22,2),
        (23,23,2),(24,24,1),(24,24,1),(30,30,1)]
assert sum(G//c*s for d,c,s in rows) == G
# In Sp6(2), an order-7 element has two mutually dual nonisomorphic
# degree-3 blocks, so its centralizer divides (2^3-1)^2.
assert {pow(2,i,7) for i in range(3)} == {1,2,4}
assert (2**3-1)**2 % 3
# In SU4(3) an order-7 element has a 3+1 decomposition over GF(9);
# its GL-centralizer is prime to 3. The scalar kernel has order 4.
assert [pow(9,i,7) for i in (1,2,3)] == [2,4,1]
assert (9**3-1)*(9-1) % 3
# For odd orders, Aut(U3(5)) reduces to PGU3(5) <= PGL3(25);
# Aut(L3(4)) reduces to PGL3(4). Semisimple projective orders
# in dimension 3 divide one of these three torus exponents.
for q in (4,25):
    assert all(t % 9 for t in (q-1,q*q-1,q*q+q+1))
def partitions(n,lo=1):
    if n==0:
        yield ()
    for i in range(lo,n+1):
        for p in partitions(n-i,i):
            yield (i,)+p
s8={lcm(*p) for p in partitions(8)}
assert not {9,21} & s8
m11={1,2,3,4,5,6,8,11}
assert 20 not in {lcm(a,b) for a in (1,2) for b in m11}
for H,h,absent in [
    ("2.Sp6(2)",2903040,{21}),
    ("U4(3).2^2",13063680,{21}),
    ("U3(5):S3",756000,{9,18}),
    ("2^4.A8",322560,{9,18,21}),
    ("L3(4).D12",241920,{9,18}),
    ("3^5:(2 x M11)",3849120,{20})]:
    missed={d for d,c,s in rows if h%d or d in absent}
    D=sum(G//c*s for d,c,s in rows if d in missed)
    print("Co3 /",H,"missed orders at least",sorted(missed),"D >=",D,
          "delta >=",Fraction(D,G),"margin >=",325*D-89*G,flush=True)
    assert 325*D>=89*G

# Construct a Co2 permutation model for a cyclic-class sieve without CTblLib.
# Fix v=4(e22-e23) in the integral-coordinate model of the Leech lattice.
# The 2300 points are decompositions v=w+(v-w) into two minimal vectors.
m24g=[list(range(1,23))+[0,23],
      [23]+[(-pow(j,-1,23))%23 for j in range(1,23)]+[0],
      [0,3,2,1,19,5,13,18,8,9,10,11,12,6,17,22,20,14,7,4,16,23,15,21]]
M24=PermutationGroup([Permutation(p) for p in m24g])
M22=M24.stabilizer(23).stabilizer(22)
pol=sum(1<<j for j in (11,9,7,6,5,1,0))
code=[0]
for j in range(12):
    code += [w^(pol<<j) for w in code]
code=sorted(w|((w.bit_count()%2)<<23) for w in code)
octads=[w for w in code if w.bit_count()==8]
assert len(octads)==759
def bits(w):
    while w:
        b=w&-w
        yield b.bit_length()-1
        w^=b
def mask_image(p,w):
    return sum(1<<p[j] for j in bits(w))

v=np.zeros(24,dtype=np.int16)
v[22],v[23]=4,-4
neighbors=set()
def save(a):
    if int(a[22])-int(a[23])==4:
        neighbors.add(tuple(map(int,a)))
for i,j in combinations(range(24),2):
    if j<22:
        continue
    for a in (4,-4):
        for b in (4,-4):
            w=np.zeros(24,dtype=np.int16)
            w[i],w[j]=a,b
            save(w)
for o in octads:
    if o>>22 != 3:
        continue
    inds=list(bits(o))
    for signs in range(256):
        if signs.bit_count()%2:
            continue
        w=np.zeros(24,dtype=np.int16)
        w[inds]=[(-2 if signs>>i&1 else 2) for i in range(8)]
        save(w)
for word in code:
    w=np.array([(-1 if word>>i&1 else 1) for i in range(24)],dtype=np.int16)
    for k in (22,23):
        u=w.copy()
        u[k]*=-3
        save(u)
assert len(neighbors)==4600
def partner(w):
    return tuple(map(int,v-w))
assert all(partner(w) in neighbors for w in neighbors)
reps=sorted(w for w in neighbors if w<partner(w))
assert len(reps)==2300
R=np.array(reps,dtype=np.int16)
point={key:i for i,w in enumerate(reps) for key in (w,partner(w))}
def induced(A):
    # A is twice an orthogonal matrix acting on column vectors.
    assert np.array_equal(A@A.T,4*np.eye(24,dtype=np.int16))
    if np.array_equal(A@v,-2*v):
        A=-A
    assert np.array_equal(A@v,2*v)
    W=R@A.T
    assert not (W%2).any()
    p=np.array([point[tuple(map(int,w))] for w in W//2],dtype=np.uint16)
    assert len(set(map(int,p)))==2300
    return p
I24=np.eye(24,dtype=np.int16)
def mon(p):
    return 2*I24[:,p].T

# A pair swap plus the two-point stabilizer generate the setwise stabilizer.
target=(23,22)
seen={(22,23):list(range(24))}
queue=deque(seen)
while target not in seen:
    u=queue.popleft()
    for g in m24g:
        k=(g[u[0]],g[u[1]])
        if k not in seen:
            seen[k]=[g[i] for i in seen[u]]
            queue.append(k)
pg=[]
K=PermutationGroup([Permutation(23)])
for p in [g.array_form for g in M22.generators]+[seen[target]]:
    a=Permutation(p)
    if not K.contains(a):
        pg.append(p)
        K=PermutationGroup([Permutation(b) for b in pg])
assert K.order()==887040
signword=next(w for w in octads if w>>22==3)
span={0,(1<<24)-1}
orbit={signword}
queue=deque(orbit)
while queue:
    w=queue.popleft()
    if w not in span:
        span |= {w^u for u in span}
    for p in pg:
        t=mask_image(p,w)
        if t not in orbit:
            orbit.add(t)
            queue.append(t)
assert len(span)==2048
mats=[mon(p) for p in pg]+[2*np.diag([(-1 if signword>>i&1 else 1) for i in range(24)]).astype(np.int16)]
tetrad=(3<<22)|3
sextet=[tetrad]+[o^tetrad for o in octads if o&tetrad==tetrad]
assert len(sextet)==6 and sum(sextet)==(1<<24)-1
A=-2*I24
for s in sextet:
    ii=list(bits(s))
    A[np.ix_(ii,ii)]+=1
A[list(bits(tetrad)),:]*=-1
mats.append(A)
gs=[induced(a) for a in mats]
print("Co2 compact generators: coordinate permutations",pg,"sign word",hex(signword),
      "sextet",[hex(s) for s in sextet],flush=True)

# Randomness supplies candidate stabilizer generators, never group orders.
# The product of transversal lengths counts distinct group elements even
# before completion. Equality to |Co2| certifies the chain and the model.
N=42305421312000
n=2300
I=np.arange(n,dtype=np.uint16)
rng=Random(423)
def invp(g):
    gi=np.empty_like(g)
    gi[g]=I
    return gi
def cyclic(g):
    seen=bytearray(n)
    out=[]
    for i in range(n):
        if not seen[i]:
            c=[]
            while not seen[i]:
                seen[i]=1
                c.append(i)
                i=int(g[i])
            out.append(c)
    return out
pool=gs+[invp(g) for g in gs]
pool=(pool*3)[:24]
def walk():
    i,j=rng.sample(range(len(pool)),2)
    a=pool[i]
    if rng.randrange(2):
        a=invp(a)
    pool[j]=pool[j][a]
    return pool[j]
for _ in range(250):
    walk()
def transversal(generators,u):
    T={u:(I,I)}
    q=deque([u])
    while q:
        i=q.popleft()
        t=T[i][0]
        for g in generators:
            j=int(g[i])
            if j not in T:
                y=g[t]
                T[j]=(y,invp(y))
                q.append(j)
    return T
def make_chain(bases,sample,initial):
    bases=list(bases)
    S=[[bases[0],list(initial),transversal(initial,bases[0])]]
    for it in range(10000):
        g=sample()
        for u,gens,T in S:
            k=int(g[u])
            if k not in T:
                gens.append(g)
                T.update(transversal(gens,u))
                break
            if k!=u:
                g=T[k][1][g]
        else:
            if np.array_equal(g,I):
                continue
            if len(S)==len(bases):
                bases.append(int(np.flatnonzero(g!=I)[0]))
            u=bases[len(S)]
            S.append([u,[g],transversal([g],u)])
        size=prod(len(T) for u,gens,T in S)
        assert size<=N
        if size==N:
            return [(u,T) for u,gens,T in S]
    raise ArithmeticError(("unfinished stabilizer chain",size))
chain=make_chain(range(24),walk,gs)
print("Co2 exact chain",[(u,len(T)) for u,T in chain],"order",prod(len(T) for _,T in chain),flush=True)
choices=[[p for p,pi in T.values()] for _,T in chain if len(T)>1]
def uniform():
    g=I
    for T in reversed(choices):
        g=rng.choice(T)[g]
    return g
# Exact invariant graph on the 2300 lines; used to distinguish cyclic
# classes and prune transporters in subsequent fusion computations.
U=2*R-v
gram=U@U.T
assert set(np.unique(abs(gram)))=={0,32,96}
adj=(gram==0)
val=np.count_nonzero(adj,axis=1)
assert len(set(val))==1 and all(np.array_equal(adj,adj[np.ix_(g,g)]) for g in gs)
print("Co2 perpendicular-line valency",int(val[0]),flush=True)
# These are witnessed orders, not yet exhaustive or certified masses.
hist=Counter()
for _ in range(800):
    p=uniform()
    cs=cyclic(p)
    hist[lcm(*map(len,cs))]+=1
print("Witnessed Co2 element orders",sorted(hist),flush=True)
```
