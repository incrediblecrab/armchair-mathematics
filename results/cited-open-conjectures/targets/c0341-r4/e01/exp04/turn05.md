```python
from itertools import product, combinations, permutations
from collections import Counter, deque
from functools import lru_cache
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc

start = monotonic()
def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

# Bridge the two mesh experiments: test the split-state matching, not
# just alternating->alternating, on the singly subdivided mesh blocks.
D = (2,2,1)
V = list(product(*(range(d+1) for d in D)))
def sh(p,a):
    return tuple(x+(j==a) for j,x in enumerate(p))
F = []
for a,b in combinations(range(3),2):
    k = 3-a-b
    for p in V:
        if p[a]<D[a] and p[b]<D[b] and p[k] in (0,D[k]):
            F.append(tuple(V.index(q) for q in (p,sh(p,a),sh(sh(p,a),b),sh(p,b))))
def edge(u,v):
    return tuple(sorted((u,v)))
E = sorted({edge(f[i],f[(i+1)%4]) for f in F for i in range(4)})
FE = [[E.index(edge(f[i],f[(i+1)%4])) for i in range(4)] for f in F]
FM = [sum(1<<j for j in f) for f in FE]
autos = []
for pi in permutations(range(3)):
    if tuple(D[i] for i in pi)!=D:
        continue
    for fl in product(range(2),repeat=3):
        h=[V.index(tuple(D[j]-p[i] if fl[j] else p[i] for j,i in enumerate(pi))) for p in V]
        autos.append([1<<E.index(edge(h[u],h[v])) for u,v in E])
pairs = list(combinations(range(5),2))
P = lambda u,c: 1+5*u+c
gate = lambda i,t: 1+5*len(V)+2*i+t
base = []
for u in range(len(V)):
    base.extend([P(u,c) for c in range(5) if c!=i] for i in range(5))
    base.extend([-P(u,c) for c in t] for t in combinations(range(5),3))
for i,f in enumerate(F):
    for t,(u,v) in enumerate(((f[0],f[2]),(f[1],f[3]))):
        base.extend([-gate(i,t),-P(u,a),-P(u,b),-P(v,a),-P(v,b)] for a,b in pairs)
W = (((0,1),(2,3),(0,4),(2,3)), ((0,1),(2,3),(0,1),(2,4)))
pin = {(i,t):[P(u,c) for u,cs in zip(f,W[t]) for c in cs]
       for i,f in enumerate(F) for t in range(2)}
def mesh(m):
    intact = [i for i,f in enumerate(FM) if not f&m]
    cap = {i:0 for i in intact}
    blk = {(i,j):0 for i,j in combinations(intact,2) if set(F[i]).isdisjoint(F[j])}
    with Solver(name='g4',bootstrap_with=base) as s:
        for j,(u,v) in enumerate(E):
            if m>>j&1:
                s.append_formula([[-P(u,a),-P(u,b),P(v,a),P(v,b)] for a,b in pairs])
            else:
                s.append_formula([[-P(u,c),-P(v,c)] for c in range(5)])
        def query(ass):
            if not s.solve(assumptions=ass):
                return False
            M=set(s.get_model())
            p=[sum(1<<c for c in range(5) if P(u,c) in M) for u in range(len(V))]
            assert all(x.bit_count()==2 for x in p)
            assert all(bool(p[u]&p[v])==bool(m>>j&1) for j,(u,v) in enumerate(E))
            ty={}
            for i in intact:
                a,b,c,d=(p[u] for u in F[i])
                assert a==c or b==d
                if a!=c or b!=d:
                    ty[i]=int(b!=d)
                    cap[i] |= 1<<ty[i]
            for i,j in blk:
                if i in ty and j in ty:
                    blk[i,j] |= 1<<(2*ty[i]+ty[j])
            return True
        for i,j in blk:
            for a,b in product(range(2),repeat=2):
                k=1<<(2*a+b)
                if not blk[i,j]&k and query(pin[i,a]+[gate(j,b)]):
                    assert blk[i,j]&k
        for i in cap:
            for t in range(2):
                if not cap[i]&(1<<t) and query(pin[i,t]):
                    assert cap[i]&(1<<t)
    return cap,blk

gen = []
for i,f in enumerate(FE):
    vs=[e+1 for e in f]
    gen.extend([-v]+[w for w in vs if w!=v] for v in vs)
    flag=1+len(E)+i
    gen.extend([-flag,a,b] for a,b in combinations(vs,2))
    gen.append([-flag]+[-a for a in vs])
gen.append(list(range(len(E)+1,len(E)+len(F)+1)))
for r in range(5,10):
    ch,bh,miss=Counter(),Counter(),[]
    orb=raw=0
    card=CardEnc.equals(list(range(1,len(E)+1)),r,top_id=len(E)+len(F))
    with Solver(name='g4',bootstrap_with=gen+card.clauses) as s:
        while s.solve():
            M=set(s.get_model())
            es=[j for j in range(len(E)) if j+1 in M]
            orbit={sum(h[e] for e in es) for h in autos}
            for m in orbit:
                s.add_clause([-(j+1) for j in bits(m)])
            m=min(orbit)
            cap,blk=mesh(m)
            ch.update(cap.values())
            bh.update(blk.values())
            miss += [(hex(m),i,x) for i,x in cap.items() if x!=3][:1]
            miss += [(hex(m),ij,x) for ij,x in blk.items() if x&9!=9 and x&6!=6][:1]
            orb+=1
            raw+=len(orbit)
    print("mesh r, labeled, orbits, cap B/C hist, block BB/BC/CB/CC hist, misses:",
          r,raw,orb,sorted(ch.items()),sorted(bh.items()),miss[:4],flush=True)

# Arbitrarily many cylinder bands, without requiring ANY internal
# square to remain intact. Each edge length is 1, 2, or 3. Longer
# paths relax length 3, since D^4 is positive and D has no zero column.
pals=[sum(1<<c for c in t) for t in pairs]
A=np.array([[int(not x&y) for y in pals] for x in pals])
assert (np.linalg.matrix_power(A,4)>0).all()
def allow(x,y,d):
    return (x&y)==0 if d==1 else (x&y)!=0 if d==2 else x!=y
for d in (1,2,3):
    assert np.array_equal(np.linalg.matrix_power(A,d)>0,
                          [[allow(x,y,d) for y in pals] for x in pals])
words=np.array(list(product(pals,repeat=4)),dtype=np.uint8)
def orbit(q):
    return tuple(sorted(sum(((int(x)>>c)&1)<<i for i,x in enumerate(q)) for c in range(5)))
keys=[orbit(q) for q in words]
oid={q:i for i,q in enumerate(dict.fromkeys(keys))}
ids=np.array([oid[q] for q in keys])
rep=words[np.unique(ids,return_index=True)[1]]
K=len(rep)
def pack(arr):
    return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")
lens=list(product((1,2,3),repeat=4))
U=(1,1,1,1)
rings=[r for r in lens if sum(r)!=5]
rm={r:pack(np.logical_and.reduce([allow(rep[:,j],rep[:,(j+1)%4],r[j])
                                  for j in range(4)])) for r in rings}
sq=sorted(bits(rm[U]),key=lambda i:(rep[i][1]!=rep[i][3],rep[i][0]!=rep[i][2]))
assert len(sq)==3
T=[[0]*K for _ in lens]
for i,q in enumerate(rep):
    ok=[[allow(q[j],words[:,j],d) for d in (1,2,3)] for j in range(4)]
    for h,v in enumerate(lens):
        good=np.ones(K,dtype=bool)
        good[:]=False
        good[ids[ok[0][v[0]-1]&ok[1][v[1]-1]&ok[2][v[2]-1]&ok[3][v[3]-1]]]=True
        T[h][i]=pack(good)
@lru_cache(maxsize=131072)
def rad(x,h):
    y=0
    t=T[h]
    for i in bits(x):
        y|=t[i]
    return y

# Reindex each next ring into a canonical dihedral orientation. Keep
# the transformation on palette orbits to transport the state exactly.
perms=[tuple((s+d*j)%4 for j in range(4)) for d in (1,-1) for s in range(4)]
ren=[[1<<oid[orbit(q[list(p)])] for q in rep] for p in perms]
def canonical(n):
    return min((tuple(n[p[j] if k<4 else p[(j+1)%4]] for j in range(4)),k)
               for k,p in enumerate(perms))
can={n:canonical(n) for n in rings}
@lru_cache(maxsize=131072)
def turn(x,k):
    return x if k==0 else sum(ren[k][i] for i in bits(x))
mins={m:{} for m,k in can.values()}
moves={}
for m in mins:
    out=[]
    for n in rings:
        ok={v for v in lens if all(m[j]+n[j]+v[j]+v[(j+1)%4]!=5 for j in range(4))}
        for v in sorted(ok):
            # For these two rings, an admissible replacement 3->1
            # strictly strengthens the transition. Testing it suffices.
            if any(d==3 and v[:j]+(1,)+v[j+1:] in ok for j,d in enumerate(v)):
                continue
            nn,k=can[n]
            out.append((lens.index(v),n,nn,k))
    moves[m]=out

def sub(s,t):
    a,b=s
    x,y=t
    return (not a&~x and not b&~y) or (not a&~y and not b&~x)
def transit(s,h,n,k):
    return tuple(sorted(turn(rad(x,h)&rm[n],k) for x in s))
ini=tuple(sorted((1<<sq[1],1<<sq[2])))
mins[U][ini]=()
Q=deque([(U,ini)])
expanded=checked=0
bad=None
timeout=False
while Q and bad is None:
    m,s=Q.popleft()
    if s not in mins[m]:
        continue
    if monotonic()-start>240:
        timeout=True
        break
    path=mins[m][s]
    expanded+=1
    for h,n,nn,k in moves[m]:
        t=transit(s,h,n,k)
        checked+=1
        f=mins[nn]
        if any(sub(u,t) for u in f):
            continue
        w=path+((h,n,k),)
        if nn==U:
            bad=(w,t)
            break
        for u in [u for u in f if sub(t,u)]:
            del f[u]
        f[t]=w
        Q.append((nn,t))
print("cylinder complete, expanded, generated transitions, invariant sizes:",
      not timeout and bad is None,expanded,checked,sorted((m,len(f)) for m,f in mins.items()),
      flush=True)
if bad:
    w,t=bad
    print("word without split perfect matching (radial, next-ring, then reindex):",
          [(lens[h],n,perms[k]) for h,n,k in w])
    s=[1<<i for i in sq]
    for h,n,k in w:
        s=[turn(rad(x,h)&rm[n],k) for x in s]
    g=tuple(sum(1<<j for j,i in enumerate(sq) if (x>>i)&1) for x in s)
    print("full A,B,C reachable rows for this word:",g)
    for rot in (False,True):
        rows=[((x&1)|((x&2)<<1)|((x&4)>>1)) if rot else x for x in g]
        cycle=next((seq for d in (1,2,3) for seq in permutations(range(3),d)
                    if all(rows[a]>>b&1 for a,b in zip(seq,seq[1:]+seq[:1]))),None)
        print("quarter-turn, cycle certifying exact delta=0 if present:",rot,cycle)
elif not timeout:
    count=0
    for m,f in mins.items():
        for s in f:
            for h,n,nn,k in moves[m]:
                t=transit(s,h,n,k)
                assert any(sub(u,t) for u in mins[nn])
                count+=1
    assert list(mins[U])==[ini]
    print("independently verified final cone transitions:",count)
    print("every admissible square-ended cylinder transports a permutation of B,C")
else:
    print("closure not established; no inference for unvisited cylinders")
```
