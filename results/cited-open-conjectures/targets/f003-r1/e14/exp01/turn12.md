```python
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations
from math import gcd, lcm
from random import Random
from time import monotonic
import numpy as np

# The 95 profiles leave three classes unaccounted for. The old profile
# cannot distinguish g from g^-1, even when they are not conjugate.
# Refine it using the *directed* cyclic order of neighbors between
# different cycles. Extra nonmixed classes consume the slack without
# assuming anything about ATLAS class letters or sampling frequencies.
start=monotonic()
sm=[[x ^ ((3<<i) if ((x>>i)^(x>>(i+1)))&1 else 0)
     for x in range(4096)] for i in range(11)]
g1=tuple(range(1,11))+(0,11)
g2=list(range(12))
for c in ((2,6,10,7),(3,9,4,5)):
    for x,y in zip(c,c[1:]+c[:1]): g2[x]=y
pentads=set(combinations(range(11),5))
while pentads:
    b=min(pentads); orbit={b}; todo=[b]
    while todo:
        b=todo.pop()
        for g in (g1,g2):
            c=tuple(sorted(g[x] for x in b))
            if c not in orbit: orbit.add(c); todo.append(c)
    if len(orbit)==66: break
    pentads-=orbit
assert len(orbit)==66
half=[2048+sum(1<<x for x in b) for b in orbit]
witt=tuple(sorted(half+[4095^b for b in half]))
def coll(p,i): return tuple(sorted(sm[i][b] for b in p))
def oriented(p,i):
    a=[sm[i][b] for b in p[0]]
    return tuple(sorted(a)),p[1]^(sum(x>y for k,x in enumerate(a) for y in a[k+1:])%2)

pieces=[]; offset=0
for j,(base,move) in enumerate((
        (3,lambda b,i:sm[i][b]),((15,240,3840),coll),
        ((tuple(3<<(2*k) for k in range(6)),0),oriented),(witt,coll))):
    idx={base:0}; pts=[base]; rows=[]
    for p in pts:
        row=[]
        for i in range(11):
            q=move(p,i)
            if q not in idx: idx[q]=len(pts); pts.append(q)
            row.append(idx[q]+offset)
        rows.append(row)
    if j==0: internal=idx.copy()
    pieces.append(np.array(rows,np.int32).T)
    assert len(pts)==(66,5775,20790,5040)[j]
    offset+=len(pts)
S=np.concatenate(pieces,axis=1)
d=offset; ix=np.arange(d,dtype=np.int32)
def swap(i,j): return list(range(i,j))+list(reversed(range(i,j-1)))
def ev(w):
    g=ix
    for i in w: g=S[i,g]
    return g
hw=[[i] for i in (0,1,2,4,5,6,8,9,10)]
for i in (0,4): hw.append(sum((swap(i+k,i+4+k) for k in range(4)),[]))
H=np.array([ev(w) for w in hw])
reps=[0,5,66,67,71,87,112,120,334,479,968,5841,5843,5856,6010,6023,
      6382,6798,10411,26631,26676,26680]
qs=[0,84,66,12,71,87,566,365,334,6580,6010,5841,2120,6967,968,6023,
    6382,8716,27700,16750,26676,31460]
t=np.full(d,-1,np.int32); t[reps]=qs
cur=np.array(reps,np.int32)
while len(cur):
    ends=H[:,cur].ravel(); edges=np.flatnonzero(t[ends]<0)
    nxt,fi=np.unique(ends[edges],return_index=True); pick=edges[fi]
    t[nxt]=H[pick//len(cur),t[cur[pick%len(cur)]]]; cur=nxt
assert np.array_equal(t[t],ix) and all(np.array_equal(t[g],g[t]) for g in H)
gens=np.vstack((S,t))
anchors=[internal[3<<i] for i in range(11)]+[66]

adj=np.empty((d,(d+7)//8),np.uint8)
root=S[0]==ix; root[0]=False
adj[0]=np.packbits(root,bitorder="little")
seen=np.zeros(d,bool); seen[0]=True; cur=np.array([0],np.int32)
while len(cur):
    ends=gens[:,cur].ravel(); edges=np.flatnonzero(~seen[ends])
    nxt,fi=np.unique(ends[edges],return_index=True); pick=edges[fi]
    if not len(nxt): break
    prev=cur[pick%len(cur)]; steps=pick//len(cur)
    for k,g in enumerate(gens):
        ids=np.flatnonzero(steps==k)
        for i in range(0,len(ids),32):
            z=ids[i:i+32]
            rows=np.unpackbits(adj[prev[z]],axis=1,count=d,bitorder="little")
            adj[nxt[z]]=np.packbits(rows[:,g],axis=1,bitorder="little")
    seen[nxt]=True; cur=nxt
assert seen.all()
def order(g):
    n=1
    for x in anchors:
        y=int(g[x]); k=1
        while y!=x: y=int(g[y]); k+=1
        n=lcm(n,k)
    return n
def inverse(g):
    p=np.empty_like(g); p[g]=ix
    return p
def power(g,n):
    r=ix
    while n:
        if n&1: r=g[r]
        n//=2
        if n: g=g[g]
    return r
def bit(x,y): return (adj[x,y>>3]>>(y&7))&1

# Group each sample's cycles by length and by the old within-cycle
# adjacency mask. For g^k only the order of the offsets changes.
def cycles(g,n):
    bylen=defaultdict(list); used=np.zeros(d,bool)
    for x in range(d):
        if used[x]: continue
        a=[]; y=x
        while not used[y]:
            used[y]=True; a.append(y); y=int(g[y])
        assert y==x
        bylen[len(a)].append(a)
    out={}
    for l,a in bylen.items():
        a=np.array(a,np.int32)
        m=np.zeros(len(a),np.uint64)
        for j in range(1,l//2+1):
            m|=bit(a[:,0],a[:,j]).astype(np.uint64)<<np.uint64(j-1)
        out[l]=(a,m)
    assert lcm(*out)==n
    return out

@cache
def change(l,m,k):
    r=0
    for j in range(1,l//2+1):
        a=(k*j)%l
        r|=((m>>(min(a,l-a)-1))&1)<<(j-1)
    return r

def invariant(C,n,k):
    groups={}
    for l,(cycles_l,masks) in C.items():
        for m in np.unique(masks):
            groups[l,change(l,int(m),k%l)]=cycles_l[masks==m]
    coarse=tuple((l,m,len(a)*l) for (l,m),a in sorted(groups.items()))
    # An anchor is a whole cycle of maximum length, never an arbitrarily
    # chosen vertex. Changing its base vertex only rotates every target
    # word, because g is a graph automorphism. Do not quotient by reversal.
    choices=sorted((len(a),m) for (l,m),a in groups.items() if l==n)
    selected=choices[:2] if choices[0][0]<=12 else choices[:1]
    sub=[]
    for count,m0 in selected:
        if count>80: continue
        per_root=[]
        for x in groups[n,m0][:,0]:
            h=sha256()
            for (l,m),a in sorted(groups.items()):
                u=bit(x,a[:,(k*np.arange(l))%l]).astype(np.uint64)
                v=u @ (np.uint64(1)<<np.arange(l,dtype=np.uint64))
                full=np.uint64((1<<l)-1)
                best=v.copy()
                for _ in range(1,l):
                    v=((v<<np.uint64(1))&full)|(v>>np.uint64(l-1))
                    np.minimum(best,v,out=best)
                h.update(np.sort(best).astype("<u8").tobytes())
            per_root.append(h.digest())
        sub.append((m0,tuple(sorted(per_root))))
    # Unequal digests certify unequal invariant data; digest equality
    # is not used as a proof of conjugacy.
    return coarse,sha256(repr(sub).encode("ascii")).hexdigest()

priority=(16,23,27,17,13,26,39,8,9,20,22,21,35,28,30,42,60)
want=set(priority); samples=defaultdict(list)
rng=Random(230010); pool=list(gens)+[inverse(x) for x in gens]
def update():
    i=rng.randrange(len(pool)); j=rng.randrange(len(pool)-1)
    if j>=i: j+=1
    p=pool[i]; q=pool[j]
    if rng.getrandbits(1): q=inverse(q)
    pool[i]=p[q] if rng.getrandbits(1) else q[p]
    return pool[i]
for _ in range(600): update()
for trial in range(3500):
    update(); g=update(); rng.randrange(6); rng.randrange(6)
    N=order(g)
    for n in priority:
        if N%n==0 and len(samples[n])<5:
            samples[n].append((trial,N//n,power(g,N//n)))
print("Reproducible generic samples per order:",[(n,len(samples[n])) for n in priority],
      flush=True)

ledger=defaultdict(dict)
def extra(): return sum(len(v)-1 for v in ledger.values())
for n in priority:
    before=extra()
    for trial,e,g in samples[n]:
        if monotonic()-start>235: break
        C=cycles(g,n)
        powers=defaultdict(list)
        for k in range(1,n):
            if gcd(k,n)>1: continue
            P,D=invariant(C,n,k)
            powers[P,D].append(k)
            ledger[n,P].setdefault(D,(trial,e,k))
        if len(powers)>len({P for P,D in powers}):
            print("Power refinement: order",n,"generic trial",trial,"base exponent",e,
                  [(sha256(repr(P).encode()).hexdigest()[:12],D[:16],ks)
                   for (P,D),ks in powers.items()],flush=True)
        if extra()>=3: break
    print("order",n,"new distinctions invisible to the old profile",extra()-before,
          "total extra",extra(),flush=True)
    if extra()>=3 or monotonic()-start>235: break

for (n,P),entries in ledger.items():
    if len(entries)>1:
        print("Split certificate",n,"old profile",sha256(repr(P).encode()).hexdigest(),
              "directed digest -> (trial, base exponent, unit power)",entries)
assert extra()<=3
print("Fi23 class-number budget: 95 +",extra(),"=",95+extra(),
      "; at most",3-extra(),"unaccounted classes.")
print("Previously certified mixed profiles: 15 + 15 + 8 + 3 + 2 = 43.")
```
