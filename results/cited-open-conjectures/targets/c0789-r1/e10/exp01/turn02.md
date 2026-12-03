```python
from itertools import product
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np

# Test unsigned AND signed Gram identities on the translation-fixed subspace.
# An unsigned profile is only a necessary condition, not a 105-factor support.
cs = np.array([1,3,3,3,3,9]+[9]*11, dtype=np.int64)
rs = np.array([1,3,3,9,3,3], dtype=np.int64)
B = np.array([
 [1,3,3,0,0,9,0,0,0,0,0,0,0,0,0,0,0],
 [1,1,0,2,0,0,0,0,0,0,3,3,3,0,0,0,3],
 [1,0,1,0,2,0,0,0,0,0,0,0,0,3,3,3,3],
 [1,0,0,0,0,1,2,2,2,2,1,1,1,1,1,1,0],
 [0,2,0,2,0,0,3,3,0,0,0,0,0,3,3,0,0],
 [0,0,2,0,2,0,3,3,0,0,3,3,0,0,0,0,0]], dtype=np.int64)
def residual(G,B):
    A=G-B.T@(rs[:,None]*B)
    assert not np.any(A%9)
    return A//9
T=residual(14*np.diag(cs)+2*np.outer(cs,cs),B)
rows=[(0,0),(0,1),(0,1),(0,2),(1,0),(1,0),(2,0),(1,1),(1,1),(2,2),(2,2)]
H=np.array([[0,int(r==0),int(c==0),int(r==1),int(c==1),2-int(r==0)-int(c==0)] for r,c in rows])
assert np.array_equal(H.T@H,T[:6,:6])
def key(x): return tuple(map(int,x))
def domain(j):
    u,v,p,q=map(int,T[1:5,j])
    total=int(16*cs[j]-rs@B[:,j])//9
    norm=int(T[j,j])
    ans=[]
    for m in range(1+min(total,4)):
        for b in range(1+min(p,q)):
            a,c=q-b,p-b
            e,f,d=u-m-a,v-m-c,total-u-v+m-b
            if min(e,f,d)<0: continue
            for i,k,l,n in product(range(a+1),range(c+1),range(b+1),range(d+1)):
                x=(m,i,a-i,e,k,c-k,f,l,b-l,n,d-n)
                if sum(t*t for t in x)==norm: ans.append(x)
    X=np.array(ans,dtype=np.int64).reshape(-1,11)
    assert np.all(X@H==T[:6,j])
    return X
D={j:domain(j) for j in range(6,17)}
assert [len(x) for x in D.values()]==[185,185,122,122,201,201,40,201,201,40,86]
sets={j:set(map(key,d)) for j,d in D.items()}
twins=[(1,2),(4,5),(7,8),(9,10)]
Gs=[g for g in D[16] if all(g[i]<=g[k] for i,k in twins)]
def triples(g,j,need):
    left=D[j][D[j]@g==T[j,16]]
    plain=D[j+2][D[j+2]@g==T[j+2,16]]
    for z in plain:
        for x in left[left@z==T[j,j+2]]:
            y=need-z-x
            if key(x)>=key(y) or key(y) not in sets[j+1]: continue
            V=np.stack([x,y,z])
            if np.array_equal(V@V.T,T[j:j+3,j:j+3]) and np.array_equal(V@g,T[j:j+3,16]):
                yield V

profiles=[]
for g in Gs:
    Es=list(triples(g,10,6-H[:,1]-2*H[:,3]-g))
    Fs=list(triples(g,13,6-H[:,2]-2*H[:,4]-g))
    if not Fs: continue
    Fa=np.stack(Fs)
    need=2+H[:,1]+H[:,2]+H[:,3]+H[:,4]+g
    for E in Es:
        good=Fa[np.all((E@Fa.transpose(0,2,1))==T[10:13,13:16],axis=(1,2))]
        for F in good:
            tail=np.vstack([E,F,g])
            A=D[6][np.all(D[6]@tail.T==T[6,10:],axis=1)]
            Z=D[8][np.all(D[8]@tail.T==T[8,10:],axis=1)]
            sums={}
            for i,x in enumerate(A):
                for y in A[i+1:][A[i+1:]@x==T[6,7]]:
                    sums.setdefault(key(x+y),[]).append((x,y))
            for i,z in enumerate(Z):
                for w in Z[i+1:][Z[i+1:]@z==T[8,9]]:
                    for x,y in sums.get(key(need-z-w),()):
                        X=np.column_stack([H,x,y,z,w,tail.T])
                        if np.array_equal(X.T@X,T):
                            profiles.append(tuple(map(key,X[:,6:].T)))
print("unsigned full orbit profiles (with stated ordering conventions):",len(profiles),flush=True)

# Choose pencil edge signs by orienting u->label/cell, label->cell,
# R->C and orienting each same-kind edge orbit cyclically. The two
# incidences of an edge have opposite signs. Averaging over the group
# of order nine justifies invariant signs, and these pencil gauges.
#
# The short fixed four-cycle has signed RR (or CC) sum of magnitude 2.
# The other short edge triples have constant sign on each triple.
# Whole cell-cell column flips and a short row flip normalize the two
# common cell-cell sums to (3,3) and (3,-3); RR and CC column flips
# independently normalize the two fixed-cycle sums to +2.
Ss=[]
for a,b in product([1,-1],repeat=2):
    Q=np.array([
      [1,3,3,0,0,9,0,0,0,0,0,0,0,0,0,0,0],
      [1,-1,0,0,0,0,0,0,0,0,3,3,3,0,0,0,3],
      [1,0,-1,0,0,0,0,0,0,0,0,0,0,3,3,3,-3],
      [1,0,0,0,0,-1,0,0,0,0,-1,-1,-1,-1,-1,-1,0],
      [0,0,0,2,0,0,3,3,0,0,0,0,0,3*a,-3*a,0,0],
      [0,0,0,0,2,0,3,-3,0,0,3*b,-3*b,0,0,0,0,0]],dtype=np.int64)
    assert np.array_equal((Q*(9//cs))@Q.T,np.diag(144//rs))
    Ss.append((Q,residual(16*np.diag(cs),Q)))
Hs=[]
for a,b,c in product([1,-1],repeat=3):
    K=H.copy()
    K[0,2]=-1
    K[[1,2],4]=[a,-a]
    K[[4,5],3]=[b,-b]
    K[[7,8],4]=[c,-c]
    K[:,5]=-K[:,1]-K[:,2]
    assert np.array_equal(K.T@K,Ss[0][1][:6,:6])
    Hs.append(K)

@lru_cache(None)
def magnitudes(x,norm):
    # Enumerate signed sums of x_i flag bits with exact squared norm.
    ans=[]
    def visit(i,left,y):
        if i==11:
            if left==0: ans.append(y)
            return
        for e in range(-x[i],x[i]+1,2):
            if e*e<=left: visit(i+1,left-e*e,y+(e,))
    visit(0,norm,())
    return np.array(ans,dtype=np.int16).reshape(-1,11)

@lru_cache(None)
def signed_col(x,norm,h,dots,j):
    A=magnitudes(x,norm)
    K=Hs[h]
    Y=A[np.all(A@K==dots,axis=1)]
    if j in (8,9): # unused cell-cell direction has a free column sign
        Y=Y[[key(y)>=key(-y) for y in Y]] if len(Y) else Y
    if j==16: # last two long rows still have free row signs
        Y=Y[(Y[:,9]>=0)&(Y[:,10]>=0)]
    return Y

def solve(ds,S,chosen):
    if not ds: return chosen.copy()
    j=min(ds,key=lambda j:len(ds[j]))
    for y in ds[j]:
        rem={}
        for k,V in ds.items():
            if k==j: continue
            W=V[V@y==S[j,k]]
            if not len(W): break
            rem[k]=W
        else:
            chosen[j]=y
            sol=solve(rem,S,chosen)
            if sol is not None: return sol
            chosen.pop(j)
    return None

start=monotonic()
stats=Counter()
found=None
for t,P in enumerate(profiles):
    if monotonic()-start>210: break
    stats["profiles_processed"]+=1
    for q,(Q,S) in enumerate(Ss):
        for h,K in enumerate(Hs):
            stats["signed_core_cases"]+=1
            ds={}
            for j in (16,12,15,6,7,10,11,13,14,8,9):
                ds[j]=signed_col(P[j-6],int(S[j,j]),h,key(S[:6,j]),j)
                if not len(ds[j]): break
            else:
                stats["all_column_domains_nonempty"]+=1
                sol=solve(ds,S,{})
                if sol is not None:
                    Y=np.column_stack([K]+[sol[j] for j in range(6,17)])
                    X=np.column_stack([H,np.array(P).T])
                    assert np.array_equal(Y.T@Y,S)
                    assert np.all(abs(Y)<=X) and not np.any((X-Y)%2)
                    full=np.vstack([Q,Y])
                    assert np.array_equal(full.T@(np.r_[rs,[9]*11][:,None]*full),16*np.diag(cs))
                    found=(t,q,h,X,Y)
                    break
        if found is not None: break
    if found is not None: break
print("signed search:",dict(stats),"elapsed",round(monotonic()-start,2))
print("exhausted without signed profile:",found is None and stats["profiles_processed"]==len(profiles))
if found is not None:
    t,q,h,X,Y=found
    print("first joint profile index, short sign case, long core case:",t,q,h)
    print("unsigned long rows:",X.tolist())
    print("signed long rows:",Y.tolist())
    print("Necessary orbit sums only; no lifted matrix or counterexample.")
```
