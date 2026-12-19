```python
import itertools as it
from collections import Counter
from math import comb
import numpy as np

def vec(d):
    return (np.arange(3**d)[:,None] // (3**np.arange(d)) % 3).astype(np.int16)

# Finish the five dimension-five profiles without guessing fiber offsets.
# For a zero-quotient subprofile, splitting several doubletons produces
# a translated additive cube. A single translate must fit in the holes.
V=vec(5); p=3**np.arange(5); q=len(V)
add=((V[:,None,:]+V[None,:,:])%3) @ p
neg=((-V)%3) @ p
U=V[list(tuple(p)+(0,4,22))]
occ=np.array(list(it.product(range(3),repeat=8)),dtype=np.int16)
su=((occ @ U)%3) @ p
H=np.bincount(occ.sum(1)*q+su,minlength=17*q).reshape(17,q)==0
over=np.array([(row[None,:]&row[add]).sum(1) for row in H])
v=vec(2); p2=3**np.arange(2)
perms=[]
for e in it.product(range(3),repeat=4):
    pm=((v @ np.array(e).reshape(2,2))%3) @ p2
    if len(set(pm.tolist()))==9:
        perms.append(pm)
def lower(m,z):
    return np.where((z>0)&(z<m),np.maximum(z+1,m-z+1),1).max(axis=-1)
seen=set(); profiles=0
for m in it.product(range(3),repeat=9):
    if sum(m)!=14 or m in seen: continue
    ma=np.array(m)
    if np.any((ma @ v)%3): continue
    seen.update(tuple(ma[pm]) for pm in perms)
    ix=np.flatnonzero(ma); mt=ma[ix]
    z=np.array(list(it.product(*(range(u+1) for u in mt))),dtype=np.int16)
    z=z[(z.sum(1)<=7)&np.all((z @ v[ix])%3==0,axis=1)]
    L=15-z.sum(1)
    if np.any(lower(mt,z)>H.sum(1)[L]): continue
    js=np.flatnonzero(mt==2); directions=[]
    for j in js:
        use=z[:,j]==1
        z1=z[use].copy(); m1=mt.copy()
        z1[:,j]-=1; m1[j]-=2
        ok=np.all(over[L[use]]>=lower(m1,z1)[:,None],axis=0)
        directions.append([a for a in range(1,q) if a<neg[a] and ok[a]])
    if not all(directions): continue
    assert max(map(len,directions))<=2
    profiles+=1
    constraints=sorted(set((int(l),tuple(np.flatnonzero(r[js]==1))) for r,l in zip(z,L)),
                       key=lambda c:(int(H[c[0]].sum()),-len(c[1])))
    alive=0; rejected=Counter()
    for dirs in it.product(*directions):
        for l,I in constraints:
            C=np.array([0],dtype=int)
            for k in I: C=np.union1d(C,add[dirs[k],C])
            hs=np.flatnonzero(H[l])
            if len(C)>len(hs) or not np.any(H[l,add[hs[:,None],C]].all(1)):
                rejected[(l,len(I))]+=1
                break
        else: alive+=1
    print("d5",m,"signed directions mod sign",directions,"assignments surviving cubes",alive,
          "first-rejection (core layer, split fibers)",dict(rejected),flush=True)
print("doubleton-only profiles retested",profiles,flush=True)

# For each rank-four core matching the 14 projected singleton values must
# have NO balanced 7:7 split in F_3^3. Compute the exact character
# contributions for this condition. The centered coefficient for a
# nontrivial scalar character is (3*N_balanced - binom(14,7))/2.
B=comb(14,7); F={}
for a in range(15):
    for b in range(a+1):
        c=14-a-b
        if not 0<=c<=b: continue
        target=2*(b+2*c)%3
        n=sum(comb(a,7-j-k)*comb(b,j)*comb(c,k) for j in range(b+1) for k in range(c+1)
              if 0<=7-j-k<=a and (j+2*k)%3==target)
        F[a,b,c]=(3*n-B)//2
        assert (3*n-B)%2==0
print("scalar profiles whose Fourier term is at most -C(14,7)/26:",
      {k:v for k,v in F.items() if 26*v<=-B})
print("min Fourier coefficient by maximum plane population",
      {a:min(f for k,f in F.items() if k[0]==a) for a in sorted(set(k[0] for k in F))})

# Classify failures of signed balancing for ANY matching of W's fourteen
# terms in each contracted rank-three quotient. Individual edge signs
# do not matter. Test all seven-edge projective multisets, including
# loops, and distinguish the elementary obstruction of a coloop.
V=vec(3); p=3**np.arange(3); add=((V[:,None,:]+V[None,:,:])%3) @ p
neg=((-V)%3) @ p
reps=[0]+[a for a in range(1,27) if a<neg[a]]
P=V[reps[1:]]
orth=(P @ V.T)%3!=0
tally=Counter(); samples={}
def grow(start,edges,D,projection_weights):
    if len(edges)==7:
        if D[0]: return
        coloop=bool(np.any(projection_weights==1))
        key=(coloop,len(set(edges)-{0}),edges.count(0))
        tally[key]+=1
        samples.setdefault(key,edges)
        return
    for j in range(start,len(reps)):
        a=reps[j]
        grow(j,edges+(a,),D[add[a]]|D[add[neg[a]]],projection_weights+orth[:,a])
grow(0,(),np.arange(27)==0,np.zeros(13,dtype=int))
print("all seven-edge multisets",comb(20,7),"failures",sum(tally.values()),
      "with coloop",sum(x for k,x in tally.items() if k[0]))
print("non-coloop exceptions (support size, loops): (count, example)",{
    k[1:]:(tally[k],samples[k]) for k in sorted(tally) if not k[0]})
```
