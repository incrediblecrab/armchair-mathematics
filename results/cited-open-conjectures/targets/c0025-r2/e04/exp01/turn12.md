```python
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod
from random import Random
import numpy as np

# Fuse the Co2 cyclic classes into the Co1 action on short-vector lines.
# If an H-class has mass m in H and its elements fix F lines, its
# contribution to the covered proportion in G is exactly m/F.
N = 42305421312000
degree = 98280
G = degree*N
pg = [[8,2,1,6,14,13,3,9,0,7,21,11,12,5,4,19,16,17,18,15,20,10,22,23],
      [6,1,3,2,10,5,0,7,8,11,4,9,16,13,18,15,12,21,14,20,19,17,22,23],
      [13,16,9,0,10,1,2,19,4,21,3,8,15,11,18,5,14,6,12,17,20,7,22,23],
      [21,10,14,16,8,18,12,19,4,15,1,20,6,17,2,9,3,13,5,7,11,0,23,22]]
def bits(w):
    while w:
        b=w&-w
        yield b.bit_length()-1
        w^=b
pol=sum(1<<j for j in (11,9,7,6,5,1,0))
code=[0]
for j in range(12):
    code += [w^(pol<<j) for w in code]
code=sorted(w|((w.bit_count()%2)<<23) for w in code)
octads=[w for w in code if w.bit_count()==8]
E=np.eye(24,dtype=np.int16)
v=4*(E[22]-E[23])
sxt=[0xc00003,0xc210,0x13040,0x60028,0x100904,0x280480]
A=-2*E
for o in sxt:
    ii=list(bits(o))
    A[np.ix_(ii,ii)]+=1
A[list(bits(sxt[0])),:]*=-1
mats=[2*E[:,p].T for p in pg]+[
    2*np.diag([-1 if (0xc00571>>i)&1 else 1 for i in range(24)]).astype(np.int16),A]
short=[]
def save(w):
    if w[np.flatnonzero(w)[0]]>0:
        short.append(w)
for i,j in combinations(range(24),2):
    for b in (-4,4):
        save(4*E[i]+b*E[j])
for o in octads:
    ii=list(bits(o))
    for a in range(0,256,2):
        if not a.bit_count()%2:
            w=np.zeros(24,dtype=np.int16)
            w[ii]=[-2 if a>>k&1 else 2 for k in range(8)]
            save(w)
for a in code:
    w=np.array([-1 if a>>i&1 else 1 for i in range(24)],dtype=np.int16)
    for k in range(24):
        u=w.copy()
        u[k]*=-3
        save(u)
short=np.array(short,dtype=np.int16)
assert short.shape==(degree,24) and len({w.tobytes() for w in short})==degree
assert np.all((short**2).sum(axis=1)==32)
W=short[np.abs(short[:,22]-short[:,23])==4].copy()
W[W[:,22]-W[:,23]==-4]*=-1
def partner(w):
    return tuple(map(int,v-w))
R=np.array(sorted(t for w in W if (t:=tuple(map(int,w)))<partner(w)),dtype=np.int16)
n=len(R)
assert n==2300 and len(W)==4600
ix={w:i for i,u in enumerate(R) for w in (tuple(map(int,u)),partner(u))}
I=np.arange(n,dtype=np.uint16)
I8=8*E
one=(I,I8)
def mul(g,h):
    m=g[1]@h[1]
    assert not (m%8).any()
    return g[0][h[0]],m//8
def inverse(g):
    pi=np.empty_like(g[0])
    pi[g[0]]=I
    return pi,g[1].T
gs=[]
for a in mats:
    if np.array_equal(a@v,-2*v):
        a=-a
    J=R@a.T
    assert np.array_equal(a@v,2*v) and not (J%2).any()
    p=np.array([ix[tuple(map(int,w))] for w in J//2],dtype=np.uint16)
    gs.append((p,4*a))
U=2*R-v
adj=(U@U.T==0)
rng=Random(423)
pool=((gs+[inverse(g) for g in gs])*3)[:24]
def walk():
    i,j=rng.sample(range(len(pool)),2)
    a=pool[i] if not rng.randrange(2) else inverse(pool[i])
    pool[j]=mul(pool[j],a)
    return pool[j]
def transversal(gens,u):
    T={u:(one,one)}
    q=deque([u])
    while q:
        i=q.popleft()
        t=T[i][0]
        for g in gens:
            k=int(g[0][i])
            if k not in T:
                a=mul(g,t)
                T[k]=(a,inverse(a))
                q.append(k)
    return T
for _ in range(250):
    walk()
S=[[0,list(gs),transversal(gs,0)]]
for it in range(10000):
    g=walk()
    for u,gens,T in S:
        k=int(g[0][u])
        if k not in T:
            gens.append(g)
            T.update(transversal(gens,u))
            break
        if k!=u:
            g=mul(T[k][1],g)
    else:
        if np.array_equal(g[0],I):
            assert np.array_equal(g[1],I8)
            continue
        u=len(S)
        S.append([u,[g],transversal([g],u)])
    size=prod(len(T) for u,gens,T in S)
    assert size<=N
    if size==N:
        break
assert prod(len(T) for u,gens,T in S)==N
choices=[[p for p,pi in T.values()] for u,gg,T in S if len(T)>1]
def uniform():
    g=one
    for T in reversed(choices):
        g=mul(rng.choice(T),g)
    return g
def cycles(p):
    seen=bytearray(n)
    out=[]
    for i in range(n):
        if not seen[i]:
            c=[]
            while not seen[i]:
                seen[i]=1
                c.append(i)
                i=int(p[i])
            out.append(c)
    return out
def signature(cs):
    return tuple(sorted((len(c),int(adj[c[0],c].sum())) for c in cs))
def power(g,e):
    y=one
    while e:
        if e%2:
            y=mul(y,g)
        g=mul(g,g)
        e//=2
    return y
# Reproduce the deterministic representative order of the certified
# centralizer computation, now carrying the 24-dimensional lifts too.
reps={}
vis=Counter()
for _ in range(2400):
    g=uniform()
    cs=cycles(g[0])
    shape=tuple(sorted(map(len,cs)))
    vis[shape]+=1
    if vis[shape]>15:
        continue
    sig=signature(cs)
    if sig not in reps:
        reps[sig]=g
        d=lcm(*shape)
        for e in range(2,d):
            if d%e==0:
                t=power(g,e)
                reps.setdefault(signature(cycles(t[0])),t)
# Tuples (d, centralizer, ordinary split, degree-2300 fixed points), in
# exactly the emission order from run 10, not ordered by fixed points.
rows=[
(30,30,2,0),(30,30,1,1),(28,28,1,0),(24,24,1,1),(24,24,1,1),
(23,23,2,0),(20,20,1,0),(20,20,1,0),(18,18,1,2),(16,32,1,0),
(16,32,1,2),(15,30,2,0),(15,30,1,1),(14,56,1,4),(14,28,2,0),
(12,48,1,3),(12,96,1,1),(12,288,1,5),(12,288,1,1),(12,96,1,1),
(12,48,1,1),(12,288,1,5),(12,864,1,1),(11,11,1,1),(10,120,1,0),
(10,60,1,4),(10,40,1,2),(9,54,1,2),(8,768,1,10),(8,768,1,4),
(8,512,1,0),(8,512,1,4),(8,64,1,2),(8,256,1,6),(7,56,1,4),
(6,576,1,5),(6,5184,1,5),(6,5760,1,5),(6,3456,1,17),(6,4320,1,11),
(6,288,1,7),(5,3000,1,0),(5,600,1,10),(4,3096576,1,28),(4,6144,1,12),
(4,122880,1,40),(4,73728,1,32),(4,49152,1,4),(4,1280,1,0),
(4,6144,1,16),(3,155520,1,41),(3,466560,1,5),(2,743178240,1,284),
(2,41287680,1,140),(2,1474560,1,52)]
rr=sorted(reps.items(),key=lambda z:-lcm(*(k for k,_ in z[0])))
assert len(rr)==len(rows) and sum(N//c*s for d,c,s,f in rows)+1==N
# Exact scalar products count fixed lines, identifying antipodes. Sorting
# constraints by support reduces work; there is no floating-point test.
def fixed(M):
    total=0
    for sign in (-1,1):
        eq=M-sign*I8
        X=short
        for r in sorted(eq,key=np.count_nonzero,reverse=True):
            if np.any(r) and len(X):
                X=X[X@r==0]
        total+=len(X)
    return total
events=defaultdict(Fraction)
types=defaultdict(list)
events[1]=Fraction(1,G)
for (sig,(p,M)),(d,c,s,f) in zip(rr,rows):
    assert lcm(*(k for k,_ in sig))==d and np.count_nonzero(I==p)==f
    assert np.array_equal(M@M.T,64*E) and np.array_equal(M@v,8*v)
    assert np.array_equal(power((p,M),d)[1],I8)
    k=fixed(M)
    assert k>0
    mass=Fraction(s,c*k)
    events[d]+=mass
    types[d].append((c,s,f,k))
U=sum(events.values())
D=G*(1-U)
assert D.denominator==1
D=int(D)
print("Co1 / Co2, short-vector line action |G|",G,"|H|",N,"degree",degree)
print("Co2 rows by order: (C_H, ordinary split, fix in 2300, fix in 98280)")
for d,ls in sorted(types.items()):
    print(d,ls)
print("Exact covered proportions by order:",{d:str(q) for d,q in sorted(events.items())})
print("D",D,"delta",Fraction(D,G),"325D-89|G|",325*D-89*G)
print("Degree-98280 fixed-line incidence check:",sum(
    Fraction(s,c) for d,c,s,f in rows)+Fraction(1,N))
# Use only the Co1 mass just certified. Orders missing in another H
# cannot be restored by an embedding; unobserved Co1 classes add nothing
# to these lower bounds.
for name,h in [("3^6:2.M12",3**6*2*95040),("A9 x S3",181440*6),
               ("(A4 x G2(4)):2",12*251596800*2),
               ("(A5 x J2):2",60*604800*2),
               ("(A6 x U3(3)).2",360*6048*2),
               ("2^11:M24",2048*244823040)]:
    if G%h==0:
        missing=[d for d in events if h%d]
        lb=sum((events[d] for d in missing),Fraction())
        print(name,"order-only visible missed",sorted(missing),"lower bound",lb,
              "EXCLUDED" if 325*lb>=89 else "inconclusive")
```
