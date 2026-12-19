```python
from itertools import product, permutations
from collections import defaultdict, Counter
import numpy as np

def plus(A,B):
    return sum(1<<z for z in range(4) if any(
        A>>x&1 and B>>(x^z)&1 for x in range(4)))
add = [[plus(A,B) for B in range(16)] for A in range(16)]
shift = [[add[A][1<<x] for x in range(4)] for A in range(16)]
subs = (1,3,5,9,15)
dim = {1:0,3:1,5:1,9:1,15:2}

# Exact indexed-term reachability, merging only identical states.
states = {(0,0,(1,))}
for a in range(1,67):
    states = {(M|1<<t,s^t,tuple(x|y for x,y in zip(
        J+(0,), (0,)+tuple(shift[m][t] for m in J))))
        for M,s,J in states for t in range(4)}
    for M,s,J in states:
        lam = (M&-M).bit_length()-1
        H = next(h for h in subs if shift[M][lam]&~h==0)
        if a>=5:
            assert all(J[j]==shift[H][lam if j%2 else 0] for j in range(2,a-1))
        if a>=64+dim[H]:
            assert J[64]&1
    if a in (63,64,65,66):
        print("size, states, states avoiding local 64:",
              a,len(states),sum(a<64 or not J[64]&1 for M,s,J in states))

syms = [tuple(sum(((i>>p[b])&1)<<b for b in range(3))^f for i in range(8))
        for p in permutations(range(3)) for f in range(8)]
half = defaultdict(list)
for h in product(range(8),repeat=4):
    if sum(h)%8==0:
        half[sum(h),(h[1]+h[3])%8,(h[2]+h[3])%8].append(h)
ps = [p+r for (L,y,z),hs in list(half.items()) for p in hs
      for r in half.get((24-L,-y%8,-z%8),())]
ok = np.zeros((8,)*8,dtype=bool)
ok[tuple(np.array(ps).T)] = True
for ax in range(8):
    np.maximum.accumulate(ok,axis=ax,out=ok)
tail = np.indices((8,)*6,dtype=np.int16).sum(0)
boxes = {min(tuple(c[t] for t in perm) for perm in syms)
         for i,j in product(range(8),repeat=2)
         for r in np.argwhere((8*(i+j+tail)+72>=383)&(~ok[i,j]))
         for c in [(i,j,*map(int,r))]}
assert len(boxes)==16

# Fix even y_j. The padding tag set is u*(lambda_{f^j}+lambda_{f^k^7})+H,
# where H is the sum of the four padding fibers' tag-difference spaces.
# Thus selecting 64 pooled terms modulo H, after shifting tags at f by
# lambda_{f^j}+lambda_{f^k^7}, supplies a legal 192-profile.
nchecks=0
minwidth=1000
for c in boxes:
    hi = tuple(8*t+9 for t in c)
    lo = tuple(max(8*t+2 if t else 0,383-sum(hi)+hi[v]) for v,t in enumerate(c))
    for f in (0,7):
        for i in (1,2,4):
            j,k = sorted({1,2,4}-{i})
            for u in range(hi[f]+1):
                low=max(2+u,64+u-min(lo[f^k^7]-2,lo[f^k]-2+u))
                high=min(lo[f^j^7]-2,lo[f^j]-2+u,62)
                minwidth=min(minwidth,high-low)
                y=low+(low&1)
                assert y<=high and 0<=u<=64
                z=64+u-y
                P=[0]*8
                P[f],P[f^i]=u,64-u
                for v,m in ((f^j,y-u),(f^j^7,y),(f^k,z-u),(f^k^7,z)):
                    assert lo[v]>=5 and 2<=m<=lo[v]-2
                    P[v]=m
                assert sum(P)==192 and all(sum(P[v] for v in range(8) if v>>b&1)%64==0
                                            for b in range(3))
                nchecks+=1
print("padding orientation/u checks, minimum interval width:",nchecks,minwidth)

# If a pool of size >=66 exists, the displayed profile works even
# without quotienting tags. Otherwise 383+2*(a0+a7)<=6*65.
fix = [s for s in syms if {s[0],s[7]}=={0,7}]
def comps(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for r in comps(n-i,k-1):
                yield (i,*r)
reps=set()
for b in range(4):
    for d in range(4-b):
        for short in comps(7+b+d,6):
            a=(b,*(65-x for x in short),d)
            if all(a[f]+a[f^i]<=65 for f in (0,7) for i in (1,2,4)):
                reps.add(min(tuple(a[i] for i in s) for s in fix))

# For middle fiber v let D_v be its tag-difference space and H_v the
# sum of the four padding spaces. If no completing profile exists:
# (1) raw size <=63+dim(D_v);
# (2) shifted pool size <=63+dim(F2^2/H_v);
# (3) raw size <=63+dim((D_v+H_v)/H_v), by taking u=0.
# Each implication is the exact local 64-selection test above applied
# after translation to a subspace, or projection to a quotient.
Hs=[]; Ds=[]; Es=[]
for tup in product(subs,repeat=6):
    hrow=[]; drow=[]; erow=[]
    for v in range(1,7):
        h=1
        for w in range(1,7):
            if w not in (v,v^7):
                h=add[h][tup[w-1]]
        hrow.append(dim[h]); drow.append(dim[tup[v-1]])
        erow.append(dim[add[h][tup[v-1]]]-dim[h])
    Hs.append(hrow); Ds.append(drow); Es.append(erow)
H,D,E=[np.array(rows,dtype=np.int16) for rows in (Hs,Ds,Es)]
stats=defaultdict(lambda:[0]*5)
for a in sorted(reps):
    st=stats[sum(x>0 for x in a)]
    mid=np.array(a[1:7])
    small=np.array([a[0 if v in (1,2,4) else 7] for v in range(1,7)])
    A=(mid<=63+D).all(axis=1)
    B=A & (mid+small<=65-H).all(axis=1)
    C=B & (mid<=63+E).all(axis=1)
    st[0]+=1; st[1]+=len(D); st[2]+=int(A.sum()); st[3]+=int(B.sum()); st[4]+=int(C.sum())
    if C.any():
        print("SURVIVOR",a,tuple(product(subs,repeat=6))[np.flatnonzero(C)[0]])
print("occupancy: [size orbits, assignments, after local, after pool, after projected raw]")
for k in sorted(stats):
    print(k,stats[k])
for b,d in ((0,0),(0,1),(0,2),(0,3),(1,1),(1,2)):
    small=np.array([b if v in (1,2,4) else d for v in range(1,7)])
    upper=b+d+np.minimum(63+E,65-H-small).sum(axis=1)
    print("small pair, maximum total under projected bounds:",(b,d),int(upper.max()))
```
