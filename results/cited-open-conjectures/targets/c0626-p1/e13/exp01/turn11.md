```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import numpy as np

# For a common actual pair direction d, classify EVERY cell by its number
# of d-pairs. After projection modulo d its distinct occupied points have
# multiplicities 1 or 2. Use the same coordinates for all balanced quotas.
profiles = [
 (3,0,1,2,2,3,2,2,3), (3,1,1,1,2,2,2,3,3),
 (3,1,2,1,2,3,2,3,1), (3,1,2,1,2,3,3,1,2),
 (3,1,2,1,3,2,2,2,2), (4,1,2,1,1,2,2,2,3),
 (5,0,2,1,1,2,3,2,2), (5,0,3,1,2,2,1,2,2),
 (5,1,1,1,1,2,2,3,2), (5,1,2,1,2,2,2,2,1),
 (6,1,1,1,2,2,1,2,2), (7,0,1,1,2,2,2,2,1),
 (7,1,1,1,1,1,2,2,2)]
Y=np.array([(i%3,i//3) for i in range(9)],dtype=np.int16)
p4=3**np.arange(4)
Q=np.arange(81)[:,None]//p4%3
p5=3**np.arange(5)
v=np.arange(243)[:,None]//p5%3
V=np.column_stack((v,-v.sum(axis=1)%3))
U=(V==1).sum(axis=1)==(V==2).sum(axis=1)
assert U.sum()==141
roots=(1,4,14,40,121,125)
normals=Q[np.arange(81)<((-Q)%3)@p4]
data={}
for d in roots:
    i=np.flatnonzero(v[d])[0]
    def pi(a):
        return np.delete((a-a[...,i,None]*int(v[d,i])*v[d])%3,i,axis=-1)
    H=Q[sorted(set(range(81))-set(map(int,pi(v[U])@p4)))]
    if not len(H): continue
    # In coordinates d_j=e_j-e_6 the prescribed sum of W is (1,...,1).
    sig=pi(np.ones(5,dtype=int))
    sep=normals[np.all(normals@H.T%3!=0,axis=1)]
    basis=[]; span={0}; prefix=np.zeros(len(H),dtype=int); masks=[]
    while len(span)<81:
        cand=[a for a in sep if int(a@p4) not in span]
        if not cand: break
        a=min(cand,key=lambda a:len(set(prefix+3**len(basis)*(H@a%3))))
        prefix=prefix+3**len(basis)*(H@a%3)
        basis.append(a); mask=np.zeros(3**len(basis),dtype=bool)
        mask[prefix]=True; masks.append(mask)
        span={int(((Q[x]+k*a)%3)@p4) for x in span for k in range(3)}
    data[d]=(H,sig,sep,np.array(basis),masks)
    print("direction, holes, nonvanishing projective forms, basis rank:",
          d,len(H),len(sep),len(basis),flush=True)

sel=np.zeros((48620,18),dtype=np.int8)
ix=np.array(list(combinations(range(18),9)))
sel[np.arange(len(ix))[:,None],ix]=1
@lru_cache(None)
def parts(n):
    if n==0: return ((),)
    out=[]
    for z in parts(n-1):
        bit=1<<(n-1)
        out.append(z+(bit,))
        for i in range(len(z)): out.append(z[:i]+(z[i]|bit,)+z[i+1:])
    return tuple(out)
@lru_cache(None)
def ternary(n):
    return (np.arange(3**n,dtype=np.int32)[:,None]//(3**np.arange(n))%3).astype(np.int8)

def solve_shape(p,nd,bal):
    # All projected coordinates X are unknown in F_3^4. A pair of
    # d-pairs both split by a nine-subset fills <d> by reorientation.
    # Therefore its signed difference sum (selected minus unselected)
    # must land in H_d. This is a joint linear image constraint.
    gy=[]; wt=[]; idx=0; cols=[]
    for y,n in enumerate(p):
        for m in [2]*nd[y]+[1]*(n-2*nd[y]):
            gy.append(y); wt.append(m)
            cols.append(bal[:,idx:idx+m].sum(axis=1)); idx+=m
    assert idx==18
    g=len(gy); wt=np.array(wt,dtype=np.int8)
    quota=np.array(cols,dtype=np.int8).T
    quota=quota[((quota==1)&(wt==2)).sum(axis=1)>=2]
    # Subtract an affine function of Y to fix three coordinate vectors
    # to zero. This preserves the prescribed total, signed differences,
    # within-cell distinctness and zero sums above transverse triples.
    fix=next((a,b,c) for a,b,c in combinations(range(g),3)
             if ((Y[gy[b],0]-Y[gy[a],0])*(Y[gy[c],1]-Y[gy[a],1])
                 -(Y[gy[b],1]-Y[gy[a],1])*(Y[gy[c],0]-Y[gy[a],0]))%3)
    free=[i for i in range(g) if i not in fix]
    k=len(free); pw=3**np.arange(k)
    e=(2*quota[:,free]-wt[free])%3
    keys=np.unique(np.minimum(e@pw,((-e)%3)@pw))
    if 0 in keys: return {d:"zero signed vector" for d in data}
    c=ternary(k)[keys]
    # For any linear form nonvanishing on H, its scalar labeling R must
    # be nonzero on EVERY row of c. Enumerate such labelings exactly.
    rng=np.random.default_rng(411)
    c=c[rng.permutation(len(c))]
    R=ternary(k)
    for i in range(0,len(c),12):
        R=R[np.all(R@c[i:i+12].T%3!=0,axis=1)]
        if not len(R): break
    if not len(R):
        return {d:"no scalar labeling" if len(info[2]) else "unknown"
                for d,info in data.items()}
    totals=R@wt[free]%3
    # f(X) must be nonzero for distinct projected groups in one cell;
    # likewise for a transverse zero-triple containing >=2 doubled
    # groups: otherwise their endpoint choices lift to a collinear triple.
    I=np.eye(g,dtype=np.int8)
    fs=[I[a]-I[b] for a,b in combinations(range(g),2) if gy[a]==gy[b]]
    fs.extend(I[a]+I[b]+I[b1] for a,b,b1 in combinations(range(g),3)
              if wt[a]+wt[b]+wt[b1]>=5 and
              not np.any((Y[gy[a]]+Y[gy[b]]+Y[gy[b1]])%3))
    F=np.array(fs,dtype=np.int8).reshape(-1,g)[:,free]
    val=F@R.T%3
    allowed={}
    for m in range(3):
        q=val[:,totals==m]
        allowed[m]=np.stack([np.any(q==j,axis=1) for j in range(3)],axis=1)
    ans={}
    for d,(H,sig,sep,basis,masks) in data.items():
        mass=sep@sig%3
        if any(not np.any(totals==m) for m in mass):
            ans[d]="prescribed total"; continue
        poss=np.ones((len(F),80),dtype=bool)
        for a,m in zip(sep,mass):
            poss &= allowed[int(m)][:,Q[1:]@a%3]
        if not np.all(np.any(poss,axis=1)):
            ans[d]="forced projected collision"; continue
        if len(basis)!=4 or len(R)>512:
            ans[d]=f"unknown(rank={len(basis)},rows={len(R)})";continue
        # Simultaneously select rows for four independent forms. Each
        # prefix is tested against the corresponding projection of H.
        # An operation cap means 'unknown', never exclusion.
        evals=R@c.T%3
        choices=[np.flatnonzero(totals==m) for m in basis@sig%3]
        tested=[0]
        def dfs(i,z,bad):
            for j in choices[i]:
                tested[0]+=1
                if tested[0]>30000: return None
                zz=z+3**i*evals[j].astype(np.int16)
                if not masks[i][zz].all(): continue
                bb=bad & (val[:,j]==0)
                if i==3:
                    if not bb.any(): return True
                else:
                    res=dfs(i+1,zz,bb)
                    if res is not False: return res
            return False
        res=dfs(0,np.zeros(len(c),dtype=np.int16),np.ones(len(F),dtype=bool))
        ans[d]="joint image impossible" if res is False else "projected map" if res else "unknown(budget)"
    return ans

for p in profiles:
    yp=np.repeat(np.arange(9),p)
    bal=sel[np.all((sel@Y[yp])%3==0,axis=1)]
    starts=np.cumsum((0,)+p)
    quotas=np.unique(np.column_stack([bal[:,a:b].sum(axis=1)
                     for a,b in zip(starts[:-1],starts[1:])]),axis=0)
    tiny=tuple(i for i,n in enumerate(p) if n==2)
    rules=set()
    for j in quotas:
        t=int(np.minimum(j,p-j).sum())
        if t>=6: rules.add((sum(1<<i for i,x in enumerate(tiny) if j[x]==1),t))
    classes=set()
    for part in parts(len(tiny)):
        if all(max(((a&mask).bit_count() for a in part),default=0)>=t-3
               and sum((a&mask).bit_count()>=2 for a in part)<=1 for mask,t in rules):
            C=max(part,key=int.bit_count)
            assert C.bit_count()>=3
            classes.add(tuple(x for i,x in enumerate(tiny) if C>>i&1))
    stats=Counter(); remaining=[]; count=0
    for C in sorted(classes):
        ranges=[(int(i in C),) if n==2 else range(n//2+1) for i,n in enumerate(p)]
        for nd in product(*ranges):
            result=solve_shape(p,nd,bal);count+=1
            stats.update(result.values())
            openroots=[d for d,s in result.items() if s.startswith(("unknown","projected map"))]
            if openroots: remaining.append((nd,openroots))
    print("profile",p,"actual-pair shapes",count,"direction cases",dict(stats),
          "open shapes",len(remaining),"first",remaining[:3],flush=True)
```
