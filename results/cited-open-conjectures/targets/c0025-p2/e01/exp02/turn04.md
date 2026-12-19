```python
import numpy as np
from collections import deque
from itertools import product
from random import Random
from base64 import b64encode
from zlib import compress

# Reconstruct the action of 2.U6(2) on the 2816 individual
# noncommuting neighbors, not merely on the 1408 unordered pairs.
M = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], dtype=np.uint8)
sq = np.array([0,1,3,2], dtype=np.uint8)
bits = 4**np.arange(6)
V = np.array([v for v in product(range(4),repeat=6) if any(v)
              and next(x for x in v if x)==1 and sum(map(bool,v))%2==0],dtype=np.uint8)
code = np.full(4096,-1,dtype=int)
for c in [1,2,3]: code[M[c,V]@bits]=np.arange(693)
I=np.eye(6,dtype=np.uint8)
rv=[I[i]^I[i+1] for i in range(5)]+[I[0]^M[2,I[1]], I[0]^I[1]^I[2]^I[3]]
R=[I^M[v[:,None],sq[v[None,:]]] for v in rv]
def mul(A,B): return np.bitwise_xor.reduce(M[A[:,:,None],B[None,:,:]],axis=1)
P=np.array([code[mul(V,r.T)@bits] for r in R])
roots=np.where((np.count_nonzero(V,axis=1)==2) |
               ((np.count_nonzero(V,axis=1)==6) &
                (np.sum((V==2).astype(int)+2*(V==3),axis=1)%3==0)))[0]
def key(v): return np.sort(v).astype("<u2").tobytes()
seen={key(roots)}; todo=deque([roots])
while todo:
    b=todo.popleft()
    for p in P:
        k=key(p[b])
        if k not in seen: seen.add(k); todo.append(np.frombuffer(k,dtype="<u2"))
    assert len(seen)<=1408
assert len(seen)==1408
keys=sorted(seen)
index={k:i for i,k in enumerate(keys)}
blocks=np.stack([np.frombuffer(k,dtype="<u2") for k in keys])
Q=np.array([[index[key(p[b])] for b in blocks] for p in P])
N=len(blocks); ng=len(R); assert all(sum(q==np.arange(N))==256 for q in Q)

# A commuting-neighbor transposition r that fixes an unordered pair
# {y,tyt} fixes it pointwise: ryr=tyt would give yry=yty by the
# 3-transposition braid relations, hence r=t. Thus fixed loops have
# voltage zero. Involutivity gives one variable per undirected edge;
# changing fiber labels makes all spanning-tree voltages zero.
tree=set(); visited={0}; todo=deque([0])
while todo:
    b=todo.popleft()
    for j,q in enumerate(Q):
        c=int(q[b])
        if c not in visited:
            visited.add(c); todo.append(c); tree.add((j,min(b,c)))
assert len(visited)==N
var=[[0]*N for _ in R]; nv=0
for j,q in enumerate(Q):
    for b,c in enumerate(q.tolist()):
        if b<c and (j,b) not in tree:
            var[j][b]=var[j][c]=1<<nv; nv+=1
print("Gauge-fixed voltage variables:",nv,flush=True)

# Every projective root has a unique lift that is a commuting-neighbor
# transposition. Its conjugate by generator j is the lift of j(root).
v0=int(code[rv[0]@bits])
words={v0:()}; todo=deque([v0])
while todo:
    a=todo.popleft()
    for j,p in enumerate(P):
        b=int(p[a])
        if b not in words: words[b]=words[a]+(j,); todo.append(b)
assert len(words)==693
refwords={a:w[::-1]+(0,)+w for a,w in words.items()}
def cancel(w):
    s=[]
    for j in w:
        if s and s[-1]==j: s.pop()
        else: s.append(j)
    return tuple(s)
rels=set()
for j,v in enumerate(rv):
    rels.add(cancel((j,)+refwords[int(code[v@bits])]))
for a,w in refwords.items():
    for j in range(ng):
        rels.add(cancel((j,)+w+(j,)+refwords[int(P[j,a])]))
rels.discard(())
rels=sorted(rels,key=lambda w:(len(w),w))
q=Q.tolist()
basis={}
def constrain(w,b):
    v=0; start=b
    for j in w: v^=var[j][b]; b=q[j][b]
    assert b==start
    while v:
        k=v.bit_length()-1
        if k not in basis: basis[k]=v; break
        v^=basis[k]
rng=Random(3510)
# If nullity one is reached from a subset, checking the remaining
# relations on the single solution proves this is the full kernel.
for w in rels:
    for b in rng.sample(range(N),min(N,128)): constrain(w,b)
    if len(basis)>=nv-1: break
if len(basis)<nv-1:
    for w in rels:
        for b in range(N): constrain(w,b)
        if len(basis)>=nv-1: break
free=sorted(set(range(nv))-set(basis))
print("Nullity after relation constraints:",len(free),flush=True)
if len(free)==1:
    x=1<<free[0]
    for k,row in sorted(basis.items()):
        if (row&x).bit_count()%2: x|=1<<k
    signs=np.array([[bool(x&v) for v in vv] for vv in var],dtype=np.uint8)
    def signed_word(w):
        p=np.arange(N); s=np.zeros(N,dtype=np.uint8)
        for j in w: s^=signs[j,p]; p=Q[j,p]
        return p,s
    for w in rels:
        p,s=signed_word(w)
        assert np.array_equal(p,np.arange(N)) and not np.any(s)
    print("All conjugation relations verified:",len(rels))
    # Certify this is not the split group acting on two copies: exhibit
    # a word whose projective permutation is identity but flips all pairs.
    from math import lcm
    def order(p):
        seen=set(); n=1
        for i in range(len(p)):
            if i in seen: continue
            j=i; k=0
            while j not in seen: seen.add(j); j=int(p[j]); k+=1
            n=lcm(n,k)
        return n
    for _ in range(1000):
        w=tuple(rng.randrange(ng) for _ in range(25))
        p,s=signed_word(w); k=order(p)
        if k>200: continue
        t=np.zeros(N,dtype=np.uint8); u=np.arange(N)
        for _ in range(k): t^=s[u]; u=p[u]
        if np.all(t):
            print("Central flip witness (word, exponent):",w,k); break
    else: raise RuntimeError("no certified central flip")
    print("SIGNBITS",b64encode(compress(np.packbits(signs.ravel()).tobytes(),9)).decode())
    print("Generator roots:",[v.tolist() for v in rv],"block order: lexicographic little-endian uint16 keys")
```
