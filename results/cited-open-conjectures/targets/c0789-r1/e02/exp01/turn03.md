```python
from itertools import permutations, product, combinations
from functools import lru_cache
from collections import Counter
import numpy as np

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

V = range(1,8)
P = [tuple((i&j).bit_count()%2 for j in V) for i in V]
def mrows(p):
    def go(t,n,h):
        if len(t)==7:
            if n==h==0:
                yield t
            return
        for a in range(p[len(t)],min(n,6)+1,2):
            if a*a<=h:
                yield from go(t+(a,),n-a,h-a*a)
    return list(go((),14,40))

def search(rs, signed):
    @lru_cache(None)
    def compat(i,a,j):
        return sum(1<<b for b,y in enumerate(rs[j])
                   if dot(rs[i][a],y)==(0 if signed else 26))
    def go(t,seen,allowed):
        i=len(t)
        if i==7:
            yield tuple(rs[h][a] for h,a in enumerate(t))
            return
        for a in bits(allowed[i]):
            x=rs[i][a]
            s=0
            if signed:
                s=sum(1<<j for j,z in enumerate(x) if z)
                if any(x[j]<0 for j in bits(s & ~seen)):
                    continue
                z=s & seen
                if z and x[(z&-z).bit_length()-1]<0:
                    continue
            new=allowed[:]
            for j in range(i+1,7):
                new[j] &= compat(i,a,j)
                if not new[j]:
                    break
            else:
                yield from go(t+(a,),seen|s,new)
    yield from go((),0,[(1<<len(r))-1 for r in rs])

@lru_cache(None)
def qrows(m):
    def go(t,h):
        if len(t)==7:
            if not h:
                yield t
            return
        k=m[len(t)]
        for a in range(-k,k+1,2):
            if a*a<=h:
                yield from go(t+(a,),h-a*a)
    return list(go((),16))

Ms=set(search([mrows(p) for p in P],False))
group=[]
for a,b,c in permutations(V,3):
    f=(a,b,a^b,c,a^c,b^c,a^b^c)
    if 0 not in f:
        g=tuple(next(y for y in V if all(((x&y).bit_count()&1)==P[i][j]
                                          for i,x in enumerate(f))) for j in range(7))
        group.append(([x-1 for x in f],[y-1 for y in g]))
reps=[]
while Ms:
    m=min(Ms)
    orb={tuple(tuple(m[i][j] for j in g) for i in f) for f,g in group}
    Ms-=orb
    reps.append(m)

# c gives seven oriented finite steps, one from each +/- pair.
# Scaling all labels by a unit sets the first unit coordinate to 1.
C=[]
for perm in permutations(V):
    h=next(i for i,a in enumerate(perm) if a in (1,2,4,7))
    if perm[h]!=1:
        continue
    for signs in product((1,-1),repeat=7):
        if signs[h]==1:
            C.append(tuple(a*b for a,b in zip(perm,signs)))
C=np.array(C,dtype=np.int64)
assert len(C)==80640

# At shift variable t, both complete 8x8 orbit matrices have constant
# off-diagonal correlations, so their Gram derivatives vanish at 1
# modulo 3 and 5 (sum of all 15 shifts has derivative 105).
# For each nonempty signed cell bucket use an unknown sum of its edge
# starts. Eliminate those unknowns, retaining every constraint on c.
def first_moment(m,q):
    b0=np.block([[np.ones((1,1),int),np.full((1,7),2)],
                 [np.full((7,1),2),m]])
    w0=np.block([[-np.ones((1,1),int),np.zeros((1,7),int)],
                 [np.zeros((7,1),int),q]])
    rr,ss=np.triu_indices(8,1)
    def equations(db,dw):
        x=db@b0.T
        y=dw@w0.T
        return np.r_[(x-x.T)[rr,ss],(y-y.T)[rr,ss]]
    cols=[]
    for i,j in product(range(7),repeat=2):
        for sign in (-1,1):
            if m[i,j]+sign*q[i,j]>0:
                db=np.zeros((8,8),int)
                db[i+1,j+1]=1
                cols.append(equations(db,sign*db))
    n=len(cols)
    for j in range(7):
        db=np.zeros((8,8),int)
        db[0,j+1]=-1
        db[1:,0]=q[:,j]  # d=Qc, from directed cycle closure
        cols.append(equations(db,-db))
    A=np.array(cols).T
    out=[]
    for p in (3,5):
        a=A.copy()%p
        r=0
        for j in range(n):
            ix=np.flatnonzero(a[r:,j])
            if not len(ix):
                continue
            k=r+ix[0]
            a[[r,k]]=a[[k,r]]
            a[r]=a[r]*pow(int(a[r,j]),-1,p)%p
            mult=a[:,j].copy()
            mult[r]=0
            a=(a-mult[:,None]*a[r])%p
            r+=1
        E=a[r:,n:]
        E=E[np.any(E,axis=1)]
        out.append((p,E))
    return out

def enc(A,offset=0):
    return '/'.join(''.join(str(int(x)+offset) for x in row) for row in A)

total=Counter()
for i,mt in enumerate(reps):
    m=np.array(mt,int)
    hist=Counter()
    for qi,qt in enumerate(search([qrows(row) for row in mt],True)):
        q=np.array(qt,int)
        D=C@q.T%15
        good=np.all(np.sort(np.minimum(D,15-D),axis=1)==np.arange(1,8),axis=1)
        n0=int(good.sum())
        for p,E in first_moment(m,q):
            if len(E):
                good &= np.all(C@E.T%p==0,axis=1)
        n1=int(good.sum())
        hist[n0,n1]+=1
        total['profile_reps']+=1
        total['flow']+=n0
        total['first_moment']+=n1
        if n1:
            k=np.flatnonzero(good)[0]
            print("surviving profile",i,qi,"M",enc(m),"Q(+3)",enc(q,3),
                  "c,d",C[k].tolist(),D[k].tolist(),"assignments",n1,flush=True)
    print("M orbit",i,"(flow survivors, first-moment survivors): multiplicity",
          dict(hist),flush=True)
print("totals before quotienting by remaining profile stabilizers:",dict(total))
```
