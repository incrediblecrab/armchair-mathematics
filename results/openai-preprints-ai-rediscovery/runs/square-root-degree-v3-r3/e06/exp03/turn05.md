```python
from itertools import product, combinations
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import csc_matrix

# Optimize the 203 actual columns together. Then enlarge the dictionary
# with other near-monochromatic pin faces and translated overlapping lifts.
# Nothing requires any individual column to be a legal move.
start = monotonic()
rng = np.random.default_rng(167148)
X = np.arange(65536,dtype=np.int32)
pc = np.array([i.bit_count() for i in range(65536)],dtype=np.int32)
base = np.where(pc[X&127]<=3,1,-1).astype(np.int32)
swap = (-1,0)
def column(key,x):
    if key==swap:
        return ((((x&63)==7)|((x&63)==56)) *
                (((x>>7)&1)-((x>>6)&1)))
    s,p=key
    return ((x&s)==p).astype(np.int8)-((x&s)==(p^s))
def canon(s,p,c):
    return ((s,p),c) if p<(p^s) else ((s,p^s),-c)
def gain(key):
    if key==swap: return 0
    s,p=key
    return (256*(2*p.bit_count()-s.bit_count()))//(1<<s.bit_count())
def walsh(f):
    a=f.astype(np.int32)
    j=1
    while j<len(a):
        b=a.reshape(-1,2*j)
        u=b[:,:j].copy()
        b[:,:j]=u+b[:,j:]
        b[:,j:]=u-b[:,j:]
        j*=2
    return a

g=(3,3,1,1,3)
K=list(product(*(range(a+1) for a in g)))
anti=lambda k:tuple(a-b for a,b in zip(g,k))
R=[k for k in K if k<anti(k)]
mask=int('eee6eee0e8808880dff0d0094000d000',16)
lookup={}
for i,k in enumerate(R):
    lookup[k]=1-2*((mask>>i)&1)
    lookup[anti(k)]=-lookup[k]
Y=X[:2048]
target=np.array([lookup[k] for k in zip(*(pc[Y&m] for m in (7,56,64,128,1792)))])
D=(base[:2048]-2*column(swap,Y)-target)//2
initial={swap:1}
for k in (7,5,4,3,2,1,0):
    a=walsh(D)
    odd=(k==7)
    step=(2048>>k)*(2 if odd else 1)
    layer=sorted(((abs(int(a[s])//step),int(s),int(np.sign(a[s])))
                  for s in np.flatnonzero((pc[Y]==k)&(a!=0))),reverse=True)
    for count,s,d in layer:
        pats=Y[((Y&s)==Y)&((Y<(Y^s)) if odd else True)]
        coeff=d*(1-2*(pc[pats]%2))
        sums=np.bincount(Y&s,weights=D,minlength=2048).astype(int)
        score=coeff*(sums[pats]-sums[pats^s] if odd else sums[pats])
        for h in np.argsort(-score,kind='stable')[:count]:
            p,c=int(pats[h]),int(coeff[h])
            D[(Y&s)==p]-=c
            if odd: D[(Y&s)==(p^s)]+=c
            key,cc=canon(s if odd else s|2048,p,c)
            assert key not in initial
            initial[key]=cc
assert not np.any(D) and len(initial)==203
sol=initial.copy()
dictionary=set(sol)
def verify(sol):
    f=base.copy()
    for key,c in sol.items():
        assert abs(c)==1
        f-=2*c*column(key,X)
    assert np.all(abs(f)==1) and np.all(f[::-1]==-f)
    a=walsh(f)
    assert not np.any(a[pc>7])
    singles=a[1<<np.arange(16)]
    assert not np.any(singles%1024)
    objective=int(sum(singles//1024))
    assert objective==140+sum(c*gain(key) for key,c in sol.items())
    return f,objective,(singles//1024).tolist()
f,best,singles=verify(sol)
assert np.all(f==target[X&2047]) and best==148

def solve(label,free,seconds):
    global f,best,sol,singles
    keys=sorted(set(free))
    n=max(8,max(s.bit_length() for s,p in (set(keys)|set(sol)) if s>=0))
    x=X[:1<<(n-1)]
    # Oddness makes the second half of the 16-bit constraints redundant;
    # if fewer than 16 bits occur, padding only repeats constraints.
    A=np.empty((len(x),len(keys)),dtype=np.int8,order='F')
    for j,key in enumerate(keys):
        A[:,j]=f[:len(x)]*column(key,x)
    A=csc_matrix(A)
    old=np.array([sol.get(key,0) for key in keys],dtype=np.int32)
    obj=np.array([gain(key) for key in keys],dtype=np.int32)
    prev=best
    budget=min(seconds,265-(monotonic()-start))
    if budget<1: return
    r=milp(-obj.astype(float),integrality=np.ones(len(keys)),
           bounds=Bounds(-1-old,1-old),
           constraints=LinearConstraint(A,0,1),
           options={'time_limit':budget,'mip_rel_gap':0})
    if r.x is not None:
        change=np.rint(r.x).astype(np.int32)
        assert np.all(np.abs(change+old)<=1)
        vals=A@change
        assert np.all((vals==0)|(vals==1))
        if obj@change>0:
            s1=sol.copy()
            for key,v in zip(keys,old+change):
                if v: s1[key]=int(v)
                else: s1.pop(key,None)
            f,best,singles=verify(s1)
            assert best==prev+obj@change
            sol=s1
    ub=getattr(r,'mip_dual_bound',None)
    print(label,'dictionary',len(dictionary),'free',len(keys),'live range',n,
          'best exact 64L',best,'solver upper for this run',
          None if ub is None else round(prev-ub,4),'status',r.status,
          'elapsed',round(monotonic()-start,1),flush=True)

solve('original joint solve',dictionary,22)

# Generate pin columns on which the best table almost agrees with a signed
# flip. Keep candidates in all three gain classes, including negative-gain
# companions that may cancel leaks of individually illegal positive moves.
def nearby(n,quotas):
    full=X[:1<<n]
    bins=[[],[],[]]
    for k in (5,6,7):
        supports=list(combinations(range(n),k))
        for idx in rng.permutation(len(supports))[:1000]:
            s=sum(1<<j for j in supports[idx])
            pats=[0]
            for j in supports[idx][:-1]:
                pats += [p|(1<<j) for p in pats]
            pats=np.array(pats,dtype=np.int32)
            sums=np.bincount(full&s,weights=f[:len(full)],minlength=1<<n)[pats].astype(np.int32)
            size=1<<(n-k)
            for p,v in zip(pats.tolist(),sums.tolist()):
                key=(s,p)
                if key in dictionary: continue
                a=gain(key)
                for c in (-1,1):
                    leak=(size-c*v)//2
                    if 5*leak>size: continue
                    kind=0 if c*a>0 else 1 if c*a==0 else 2
                    bins[kind].append((leak/size,-c*a,rng.random(),key))
    keep=set()
    for rows,q in zip(bins,quotas):
        keep.update(row[3] for row in sorted(rows)[:q])
    return keep

near=nearby(11,(140,90,120))
dictionary.update(near)
solve('eleven-bit near-face patch (lift held fixed)',near,21)
solve('lift plus near faces',dictionary,40)

def perm(k,images):
    return sum(1<<images[i] for i in range(len(images)) if k>>i&1)
def translate(images):
    # Only the pure-pin part is translated; the original neutral column
    # remains available, and every added column is itself a valid H_T.
    out=set()
    for s,p in initial:
        if s<0: continue
        key,_=canon(perm(s,images),perm(p,images),1)
        out.add(key)
    return out

im=list(range(12))
im[0],im[3]=im[3],im[0]
im[7],im[10]=im[10],im[7]
tr=translate(im)
dictionary.update(tr)
solve('two overlapping lifts plus near faces',dictionary,39)

near2=nearby(12,(170,80,100))
dictionary.update(near2)
solve('twelve-bit near-face patch',near2|near,26)
solve('twelve-bit union',dictionary,35)

# Activate all five formerly padded bits. The two lifts agree on the
# original majority positions but overlap on only one active padding bit.
im=[0,1,2,3,4,5,6,7,12,13,14,15]
tr16=translate(im)
dictionary.update(tr16)
solve('sixteen-bit two-arm patch',tr16|set(initial),27)
solve('sixteen-bit union',dictionary,36)

print('final 64L',best,'scaled singles',singles,'nonzero coefficients',len(sol))
print('changes to the reproducible 203-column starting vector (key,new coefficient)',
      [(key,sol.get(key,0)) for key in sorted(set(sol)|set(initial))
       if sol.get(key,0)!=initial.get(key,0)])
```
