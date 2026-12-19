```python
from fractions import Fraction as F
from collections import Counter
from itertools import product, permutations
from time import monotonic
import random
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

cut = F(89,325)
dist = {0:3939729408,1:3394524672,2:782369280,3:774918144,5:215051760,
        7:42577920,9:4730880,10:24837120,13:17297280,18:197120,21:249480,
        37:166320,45:118272,53:62370,181:693,693:1}
U = sum(dist.values())
assert U == 9196830720
def E(c):
    return sum(F(v,U*(c+a)) for a,v in dist.items())

# X is the number of fixed points in one Fischer action. In its point
# stabilizer X=1+A+B (commuting and noncommuting neighbours). For the
# next Fischer action, delta >= E_stab[1/(1+X)] by size bias.
# For loss L in replacing 1/(c+A+B) by 1/(c+A), transitivity on
# noncommuting neighbours gives L=E_pair[1/((c+A)(c+A+B))].
# Here "pair" means fixing both endpoints of an ordered noncommuting
# pair. The third transposition is also fixed, so B>=2.
def loss(a):
    return F(1,(2+a)*(4+a))

# Fi22 pair stabilizer projects isomorphically to the Mitchell group
# in PSU6(2). Calculate its expectation of loss(A) without enumerating
# 6.5 million elements, by fixing an isotropic line.
def mul(x,y):
    t=(x if y&1 else 0)^((x<<1) if y&2 else 0)
    return t^(7 if t&4 else 0)
def norm(v):
    x=next(a for a in v if a)
    return tuple(mul(mul(x,x),a) for a in v)
lines=sorted({norm(v) for v in product(range(4),repeat=6)
              if any(v) and sum(x!=0 for x in v)%2==0})
idx={v:i for i,v in enumerate(lines)}
def trans(v):
    arr=[]
    for x in lines:
        s=0
        for a,b in zip(v,x):
            s ^= mul(mul(a,a),b)
        arr.append(idx[norm(tuple(b^mul(s,a) for a,b in zip(v,x)))])
    return Permutation(arr)
roots=[(1,)*6,(1,2,0,0,0,0)]
for j in range(5):
    roots.append(tuple(int(i in (j,j+1)) for i in range(6)))
M=PermutationGroup([trans(v) for v in roots])
assert M.order()==6531840
law=Counter()
for orb in M.orbits():
    S=M.stabilizer(min(orb))
    m=int(S.order())
    assert m*len(orb)==6531840
    counts=Counter(sum(i==j for i,j in enumerate(g))
                   for g in S.generate_schreier_sims(af=True))
    assert sum(counts.values())==m and 0 not in counts
    for a,z in counts.items():
        law[a]+=F(z,m*a)
law[0]=1-sum(law.values())
assert min(law.values())>=0 and sum(a*w for a,w in law.items())==len(M.orbits())
ub_loss22=sum(w*loss(a) for a,w in law.items())
lb23=E(2)-ub_loss22
print("Mitchell group on 693: fixed points -> counts:",
      sorted((a,int(w*6531840)) for a,w in law.items()),flush=True)
print("Fi23 lower bound",lb23,"margin in proportion",lb23-cut,flush=True)

# For Fi24', first remove B from the Fi23 stabilizer expectation.
# Its resulting E_Fi22[1/(2+F22)] = 1/2 - E_H22[1/(2+F22)]/2
# is >= 1/2 - E_U[1/(3+A22)]/2. Bound the loss using the Fi23
# noncommuting-pair stabilizer Omega7(3). In the orthogonal model of
# the Fi22 Fischer space, its 3510 points are the 351 reflection lines
# and one orbit of 3159 E7 root systems. Take the smaller fixed count
# on the two outer-conjugate E7 orbits to avoid choosing a fusion.
base=F(1,2)-E(3)/2
print("Fi24 base before subtracting pair loss",base,flush=True)
V=np.array(list(product(range(3),repeat=7)),dtype=np.int16)
pw=np.array([3**i for i in range(6,-1,-1)],dtype=np.int32)
J=(np.eye(7,dtype=np.int16)+np.ones((7,7),dtype=np.int16))%3
def enc(x): return np.asarray(x%3,dtype=np.int32)@pw
def pmat(T): return enc(V@T)
def refl(v):
    q=int(v@J@v)%3
    assert q
    return (np.eye(7,dtype=np.int16)-2*q*np.outer(J@v,v))%3
def canon(v): return int(min(enc(v),enc(-v)))
def project(T,ls,look):
    images=V[ls]@T%3
    return look[np.minimum(enc(images),enc(-images))]
norms=np.sum((V@J)*V,axis=1)%3
ls=np.array([i for i in range(1,len(V)) if norms[i]==2 and i<enc(-V[i])])
assert len(ls)==351
look=np.full(len(V),-1,dtype=np.int16)
look[ls]=np.arange(351)
eight=np.column_stack([V,(-np.sum(V,axis=1))%3])
rootset=tuple(j for j,i in enumerate(ls) if
              (np.count_nonzero(eight[i])==2 or
               (np.count_nonzero(eight[i]==1)==4 and np.count_nonzero(eight[i]==2)==4)))
assert len(rootset)==63
gens=[]
for i in range(7):
    v=np.zeros(8,dtype=np.int16)
    v[i],v[i+1]=1,2
    gens.append((-refl(v[:7]))%3)
for i in (next(i for i in rootset if np.count_nonzero(eight[ls[i]])==8),
          next(i for i in range(351) if i not in rootset)):
    gens.append((-refl(V[ls[i]]))%3)
pg=[project(g,ls,look).tolist() for g in gens]
stack=[rootset]; seen={rootset}
while stack:
    c=stack.pop()
    for p in pg:
        z=tuple(sorted(map(p.__getitem__,c)))
        if z not in seen:
            seen.add(z); stack.append(z)
assert len(seen)==3159
cs=np.array(sorted(seen),dtype=np.int16)
outer=refl(V[np.flatnonzero(norms==1)[0]])
cs2=np.sort(project(outer,ls,look)[cs],axis=1)
assert tuple(cs2[0]) not in seen
def incidence(c):
    inc=np.zeros((len(c),351),dtype=bool)
    inc[np.arange(len(c))[:,None],c]=True
    return inc
ic,ic2=incidence(cs),incidence(cs2)
def cfgfix(p,c,inc):
    j=np.flatnonzero(np.all(inc[np.arange(len(c))[:,None],p[c[:,:4]]],axis=1))
    return int(np.all(inc[j[:,None],p[c[j]]],axis=1).sum())
def inverse(a):
    a=np.column_stack([a.copy()%3,np.eye(len(a),dtype=np.int16)])
    for i in range(len(a)):
        piv=next(k for k in range(i,len(a)) if a[k,i])
        a[[i,piv]]=a[[piv,i]]
        a[i]=a[i]*a[i,i]%3
        col=a[:,i].copy(); col[i]=0
        a=(a-col[:,None]*a[i])%3
    return a[:,len(a):]
def rank(a):
    a=np.array(a,dtype=np.int16,copy=True).reshape(-1,7)%3
    k=0
    for i in range(7):
        nz=np.flatnonzero(a[k:,i])
        if not len(nz): continue
        j=k+nz[0]; a[[k,j]]=a[[j,k]]
        a[k]=a[k]*a[k,i]%3
        a[k+1:]=(a[k+1:]-a[k+1:,i,None]*a[k])%3
        k+=1
    return k

# Count O_7(3)-centralizers by extending a cyclic basis, testing the
# exact Gram matrix and the relation at the end of each orbit segment.
# A class too expensive to count contributes no improvement.
rnd=random.Random(4455)
def central(T):
    basis=[]; blocks=[]
    while len(basis)<7:
        best=[]
        for i in [*rnd.sample(range(1,2187),9),*(int(enc(v)) for v in np.eye(7,dtype=np.int16))]:
            seq=[]; v=V[i]
            while rank(basis+seq+[v])>len(basis)+len(seq):
                seq.append(v); v=v@T%3
            if len(seq)>len(best):
                best=seq
            if len(basis)+len(best)==7: break
        assert best
        blocks.append((len(basis),len(best)))
        basis+=best
    mat=np.array(basis,dtype=np.int16)
    trans=mat@T@inverse(mat)%3
    gram=mat@J@mat.T%3
    choices=[]
    for i,d in blocks:
        arr=[V]
        for j in range(1,d):
            arr.append(arr[-1]@T%3)
        cand=np.stack(arr,axis=1)
        mask=np.ones(len(V),dtype=bool)
        for j in range(d):
            for k in range(j+1):
                mask &= (np.sum((arr[j]@J)*arr[k],axis=1)%3==gram[i+j,i+k])
        choices.append(cand[mask])
    calls=0
    class Budget(Exception): pass
    def rec(b,old):
        nonlocal calls
        i,d=blocks[b]; cand=choices[b]
        calls+=1
        if calls>2500: raise Budget
        if i:
            cand=cand[np.all(cand@(J@old.T)%3==gram[i:i+d,:i],axis=(1,2))]
        rel=trans[i+d-1]
        expect=(rel[:i]@old + rel[i:i+d]@cand)%3
        cand=cand[np.all(cand[:,-1]@T%3==expect,axis=1)]
        if b+1==len(blocks): return len(cand)
        return sum(rec(b+1,np.concatenate((old,v))) for v in cand)
    try: return rec(0,np.empty((0,7),dtype=np.int16))
    except Budget: return None

def cycletype(p):
    rem=set(range(len(p))); result=[]
    while rem:
        j=next(iter(rem)); n=0
        while j in rem:
            rem.remove(j); j=p[j]; n+=1
        result.append(n)
    return tuple(sorted(Counter(result).items()))

deadline=monotonic()+120
keys=set()
mass=F(0); improvement=[F(0),F(0)]
T=np.eye(7,dtype=np.int16)
for trial in range(3000):
    if monotonic()>deadline: break
    for _ in range(14): T=T@gens[rnd.randrange(len(gens))]%3
    p=project(T,ls,look)
    a=int(np.sum(p==np.arange(351)))
    b1,b2=sorted((cfgfix(p,cs,ic),cfgfix(p,cs2,ic2)))
    if a+b1==0: continue
    key=(cycletype(p.tolist()),cycletype(pmat(T).tolist()),b1,b2)
    if key in keys: continue
    keys.add(key)
    c=central(T)
    if c is None: continue
    assert c and 4*4585351680%c==0
    w=F(4,c)
    mass+=w
    for i,fx in enumerate((a,a+b1)):
        improvement[i]+=w*(loss(0)-loss(fx))
    assert mass<=1
    if base-loss(0)+improvement[0]>cut: break
    if base-loss(0)+improvement[1]>cut and trial>120: break
for label,z in zip(("351 reflection lines alone","351 lines plus E7 systems"),improvement):
    lb=base-loss(0)+z
    print("Fi24' certificate using",label,"certified O-class mass",mass,
          "loss saving",z,"delta lower bound",lb,"difference",lb-cut,flush=True)
```
