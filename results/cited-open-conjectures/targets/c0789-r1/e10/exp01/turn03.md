```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import numpy as np

# Independent check: use signed ROW norms and orthogonality, without
# prescribing signs for either short factor or any long-factor type.
c = np.array([1,3,3,3,3,9]+[9]*11)
r = np.array([1,3,3,9,3,3]+[9]*11)
w = 9//c
B = np.array([
 [1,3,3,0,0,9,0,0,0,0,0,0,0,0,0,0,0],
 [1,1,0,2,0,0,0,0,0,0,3,3,3,0,0,0,3],
 [1,0,1,0,2,0,0,0,0,0,0,0,0,3,3,3,3],
 [1,0,0,0,0,1,2,2,2,2,1,1,1,1,1,1,0],
 [0,2,0,2,0,0,3,3,0,0,0,0,0,3,3,0,0],
 [0,0,2,0,2,0,3,3,0,0,3,3,0,0,0,0,0]])
T = 14*np.diag(c)+2*np.outer(c,c)-B.T@(r[:6,None]*B)
assert not np.any(T%9)
T //= 9
types=[(0,0),(0,1),(0,1),(0,2),(1,0),(1,0),(2,0),(1,1),(1,1),(2,2),(2,2)]
H=np.array([[0,int(i==0),int(j==0),int(i==1),int(j==1),2-int(i==0)-int(j==0)] for i,j in types])
assert np.array_equal(H.T@H,T[:6,:6])

# Generate unsigned columns independently by DFS on their eleven entries.
def domain(j):
    total=int(16*c[j]-r[:6]@B[:,j])
    assert total%9==0
    target=tuple(map(int,T[1:5,j]))
    out=[]
    def visit(i,left,norm,d,x):
        if i==11:
            if left==norm==0 and not any(d): out.append(x)
            return
        if left*left>(11-i)*norm or norm>left*left or (left-norm)%2: return
        for a in range(min(left,int(norm**0.5))+1):
            e=tuple(d[k]-a*int(H[i,k+1]) for k in range(4))
            if min(e)>=0 and max(e)<=left-a:
                visit(i+1,left-a,norm-a*a,e,x+(a,))
    visit(0,total//9,int(T[j,j]),target,())
    return np.array(out,dtype=int).reshape(-1,11)
D={j:domain(j) for j in range(6,17)}
print("unsigned column domains:",[len(V) for V in D.values()],flush=True)
def key(x): return tuple(map(int,x))
def families(g,j,need):
    left=D[j][D[j]@g==T[j,16]]
    last={key(z) for z in D[j+2] if z@g==T[j+2,16]}
    for i,x in enumerate(left):
        for y in left[i+1:][left[i+1:]@x==T[j,j+1]]:
            z=need-x-y
            if key(z) in last and x@z==T[j,j+2] and y@z==T[j+1,j+2]:
                yield np.stack((x,y,z))
profiles=[]
for g in D[16]:
    if any(g[i]>g[j] for i,j in [(1,2),(4,5),(7,8),(9,10)]): continue
    E=list(families(g,10,6-H[:,1]-2*H[:,3]-g))
    F=list(families(g,13,6-H[:,2]-2*H[:,4]-g))
    for e,f in product(E,F):
        if not np.array_equal(e@f.T,T[10:13,13:16]): continue
        tail=np.vstack((e,f,g))
        V=D[6][np.all(D[6]@tail.T==T[6,10:],axis=1)]
        Z=D[8][np.all(D[8]@tail.T==T[8,10:],axis=1)]
        need=2+H[:,1]+H[:,2]+H[:,3]+H[:,4]+g
        for x,y in combinations(V,2):
            if x@y!=T[6,7]: continue
            for z,t in combinations(Z,2):
                if z@t!=T[8,9] or not np.array_equal(x+y+z+t,need): continue
                X=np.column_stack((H,x,y,z,t,tail.T))
                if not np.array_equal(X.T@X,T): continue
                A=np.vstack((B,X))
                assert np.array_equal((A*w)@A.T,14*np.diag(9//r)+18)
                assert np.all(A.sum(axis=1)==16) and np.all(r@A==16*c)
                profiles.append(A)
print("unsigned profiles:",len(profiles),flush=True)

# Gauge-independent mod-4 obstruction. If Y=A-2D is a signed profile,
# reducing both Gram identities modulo 4 gives AD^t+DA^t=I+J and
# A^tD+D^tA=I+J over F2 (all orbit weights are odd). D is supported on A.
def rank(vs):
    base={}
    for v in vs:
        while v:
            k=v.bit_length()
            if k not in base:
                base[k]=v
                break
            v^=base[k]
    return len(base)
def mod4(A):
    flags={tuple(ij):1<<i for i,ij in enumerate(zip(*np.nonzero(A)))}
    eq=[]
    for i,k in combinations(range(17),2):
        u=v=0
        for j in range(17):
            if A[i,j]%2: u^=flags.get((k,j),0)
            if A[k,j]%2: u^=flags.get((i,j),0)
            if A[j,i]%2: v^=flags.get((j,k),0)
            if A[j,k]%2: v^=flags.get((j,i),0)
        eq.extend((u,v))
    m=rank(eq)
    return m,rank([(v<<1)|1 for v in eq])
print("mod-4 coefficient/augmented ranks:",dict(Counter(mod4(A) for A in profiles)),flush=True)

# Normalize ONLY the four pencil rows: signs at the pencil point are +;
# signs on the two ends of each edge are opposite. Orient each edge class
# equivariantly. No group element reverses an edge (the group has odd order).
P=np.array([
 [1,3,3,0,0,9,0,0,0,0,0,0,0,0,0,0,0],
 [1,-1,0,0,0,0,0,0,0,0,3,3,3,0,0,0,3],
 [1,0,-1,0,0,0,0,0,0,0,0,0,0,3,3,3,-3],
 [1,0,0,0,0,-1,0,0,0,0,-1,-1,-1,-1,-1,-1,0]])
assert np.array_equal((P*w)@P.T,16*np.diag(9//r[:4]))

@lru_cache(None)
def options(x,size):
    # Every possible signed row: independently choose a signed sum for
    # each nonzero unsigned entry, then test its norm and pencil products.
    n=1
    for a in x: n*=a+1
    idx=np.arange(n)
    Y=np.zeros((n,17),dtype=np.int16)
    for j,a in enumerate(x):
        if a:
            Y[:,j]=2*(idx%(a+1))-a
            idx//=a+1
    Y=Y[(Y*Y)@w==16*(9//size)]
    Y=Y[np.all(Y@(P*w).T==0,axis=1)]
    if len(Y):
        # Only redundant choice removed: flipping the whole signed row.
        Y=Y[Y[np.arange(len(Y)),(Y!=0).argmax(axis=1)]>0]
    return Y

short1,short2=(options(key(B[i]),int(r[i])) for i in (4,5))
pairs=[np.stack((a,b)) for a,b in product(short1,short2) if (a*w)@b==0]
print("short signed domains and orthogonal pairs:",len(short1),len(short2),len(pairs),flush=True)
def clique(ds):
    if not ds: return []
    j=min(ds,key=lambda i:len(ds[i]))
    for y in ds[j]:
        rem={i:V[V@(y*w)==0] for i,V in ds.items() if i!=j}
        if all(map(len,rem.values())):
            sol=clique(rem)
            if sol is not None: return [(j,y)]+sol
    return None

stats=Counter()
prefix=Counter()
for A in profiles:
    raw=[options(key(x),9) for x in A[6:]]
    for short in pairs:
        stats["profile_short_choices"]+=1
        ds={i:V[np.all(V@(short*w).T==0,axis=1)] for i,V in enumerate(raw)}
        prefix[sum(bool(len(V)) for V in ds.values())]+=1
        if not all(map(len,ds.values())): continue
        stats["all_eleven_rows_individually_possible"]+=1
        sol=clique(ds)
        if sol is not None:
            Y=np.vstack([P,short]+[y for _,y in sorted(sol)])
            assert np.array_equal((Y*w)@Y.T,16*np.diag(9//r))
            stats["signed_profile_choices"]+=1
            if stats["signed_profile_choices"]==1: print("SIGNED PROFILE:",Y.tolist())
print("number of individually possible long rows out of eleven:",dict(sorted(prefix.items())))
print("signed row search:",dict(stats),"complete")
```
