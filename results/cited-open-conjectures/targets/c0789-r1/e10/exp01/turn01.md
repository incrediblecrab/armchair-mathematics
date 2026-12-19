```python
from itertools import product
from time import monotonic
import numpy as np

# First test a necessary condition for ALL 4,941 short pairs at once.
# Aggregate edge counts over translation orbits; do not identify translates
# of a seed with the seed itself or impose any rotation.
#
# Columns: pencil point, uR, uC, RR, CC, u-cell;
# four cell-cell directions, three R-cell classes, three C-cell classes, RC.
# Within each of the three class families, list short-covered classes first.
cs = np.array([1,3,3,3,3,9] + [9]*11, dtype=np.int64)
rs = np.array([1,3,3,9,3,3], dtype=np.int64)
B = np.array([
    [1,3,3,0,0,9, 0,0,0,0, 0,0,0, 0,0,0, 0],   # u pencil
    [1,1,0,2,0,0, 0,0,0,0, 3,3,3, 0,0,0, 3],   # R pencil
    [1,0,1,0,2,0, 0,0,0,0, 0,0,0, 3,3,3, 3],   # C pencil
    [1,0,0,0,0,1, 2,2,2,2, 1,1,1, 1,1,1, 0],   # cell pencil
    [0,2,0,2,0,0, 3,3,0,0, 0,0,0, 3,3,0, 0],   # row short
    [0,0,2,0,2,0, 3,3,0,0, 3,3,0, 0,0,0, 0],   # column short
], dtype=np.int64)
assert np.all(B.sum(axis=1) == 16)
T = 14*np.diag(cs) + 2*np.outer(cs,cs) - B.T @ (rs[:,None]*B)
assert not np.any(T % 9)
T //= 9  # Gram required of the eleven remaining rows of orbit counts

# In a long factor, at most one edge among uR and RR in total:
# two such fixed edges would co-occur in three translates. Likewise for C.
# Enumerate the resulting 3x3 contingency table, with states U, P, N
# meaning a u-label edge, a label-label edge, or neither.
states = [(int(r==0),int(c==0),int(r==1),int(c==1))
          for r,c in product(range(3),repeat=2)]
U = np.array([[0,r,c,p,q,2-r-c] for r,c,p,q in states],dtype=np.int64)
M = np.array([U[:,i]*U[:,j] for i in range(1,6) for j in range(i,6)])
rhs = np.array([T[i,j] for i in range(1,6) for j in range(i,6)])
from sympy import Matrix, linsolve
tables = list(linsolve((Matrix(M),Matrix(rhs))))
assert len(tables)==1 and all(n.is_Integer and n>=0 for n in tables[0])
tab = [int(n) for n in tables[0]]
print("forced long-factor type table (U,P,N by U,P,N):",tab,flush=True)
rows = [(0,0),(0,1),(0,1),(0,2),(1,0),(1,0),(2,0),(1,1),(1,1),(2,2),(2,2)]
assert [rows.count(t) for t in product(range(3),repeat=2)]==tab
H = U[[3*r+c for r,c in rows]]
assert np.array_equal(H.T@H,T[:6,:6])

# Enumerate integral column vectors exactly. x[0] is the number of edges
# of this class in the mixed seed; no constraint on its cycle lengths.
def domain(j):
    u,v,p,q = map(int,T[1:5,j])
    total = int(16*cs[j] - rs@B[:,j])//9
    norm = int(T[j,j])
    ans=[]
    for m in range(1+min(total,int(norm**0.5))):
        for b in range(1+min(p,q)):
            a,c = q-b,p-b
            e,f,d = u-m-a,v-m-c,total-u-v+m-b
            if min(e,f,d)<0: continue
            for i,k,l,n in product(range(a+1),range(c+1),range(b+1),range(d+1)):
                x=(m,i,a-i,e,k,c-k,f,l,b-l,n,d-n)
                if sum(t*t for t in x)==norm: ans.append(x)
    X=np.array(ans,dtype=np.int64).reshape(-1,11)
    assert np.all(X@H == T[:6,j]) and np.all(X.sum(axis=1)==total)
    return X

D={j:domain(j) for j in range(6,17)}
print("column domain sizes:",[len(D[j]) for j in D],flush=True)
def tup(x): return tuple(map(int,x))
sets={j:set(map(tup,D[j])) for j in D}
twins=[(1,2),(4,5),(7,8),(9,10)]
Gs=[g for g in D[16] if all(g[i]<=g[k] for i,k in twins)]
print("RC columns, modulo swaps of identical factor types:",len(Gs),flush=True)

# For each candidate RC column, use degree two at all three row labels
# and all three column labels to fill triples of regular edge classes.
def triples(g,j,need):
    left=D[j][D[j]@g==T[j,16]]
    plain=D[j+2][D[j+2]@g==T[j+2,16]]
    for z in plain:
        for x in left[left@z==T[j,j+2]]:
            y=need-z-x
            if tup(x)>=tup(y) or tup(y) not in sets[j+1]: continue
            V=np.stack([x,y,z])
            if np.array_equal(V@V.T,T[j:j+3,j:j+3]) and np.array_equal(V@g,T[j:j+3,16]):
                yield V

start=monotonic()
counts=[0]*5
found=None
complete=True
class Budget(Exception): pass
def checktime():
    if monotonic()-start>205: raise Budget

try:
    for g in Gs:
        checktime()
        Es=list(triples(g,10,6-H[:,1]-2*H[:,3]-g))
        Fs=list(triples(g,13,6-H[:,2]-2*H[:,4]-g))
        counts[0]+=1
        counts[1]+=len(Es)
        counts[2]+=len(Fs)
        if not Es or not Fs: continue
        Fa=np.stack(Fs)
        need=2+H[:,1]+H[:,2]+H[:,3]+H[:,4]+g
        for E in Es:
            checktime()
            good=Fa[np.all((E@Fa.transpose(0,2,1))==T[10:13,13:16],axis=(1,2))]
            counts[3]+=len(good)
            for F in good:
                tail=np.vstack([E,F,g])
                A=D[6][np.all(D[6]@tail.T==T[6,10:],axis=1)]
                Z=D[8][np.all(D[8]@tail.T==T[8,10:],axis=1)]
                if len(A)<2 or len(Z)<2: continue
                sums={}
                for i,x in enumerate(A):
                    for y in A[i+1:][A[i+1:]@x==T[6,7]]:
                        sums.setdefault(tup(x+y),[]).append((x,y))
                for i,z in enumerate(Z):
                    for w in Z[i+1:][Z[i+1:]@z==T[8,9]]:
                        for x,y in sums.get(tup(need-z-w),()):
                            X=np.column_stack([H,x,y,z,w,tail.T])
                            if np.array_equal(X.T@X,T):
                                counts[4]+=1
                                found=X
                                break
                        if found is not None: break
                    if found is not None: break
                if found is not None: break
            if found is not None: break
        if found is not None:
            complete=False
            break
except Budget:
    complete=False
print("RC processed, R triples, C triples, joint triples, full profiles:",counts)
print("exhausted:",complete,"seconds:",round(monotonic()-start,2))
if found is not None:
    print("first unsigned orbit profile, not a support:",found.tolist())
```
