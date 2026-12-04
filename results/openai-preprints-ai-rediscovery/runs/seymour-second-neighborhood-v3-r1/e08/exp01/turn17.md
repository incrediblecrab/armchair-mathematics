```python
from itertools import product, combinations, islice
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog

# Replace the grid search by a certificate valid over an entire box of
# independent fractional weakenings. Seek P,Q >= 0, Q1 >= 1, satisfying
# T(alpha)P >= Q M(alpha) for every alpha in [0,1]^d. Strictness of M
# then implies strictness of T (perturb Pw slightly if it has zeros).
# T may be a batch or a recomputed proper restriction, on either side.
n=7
u=np.arange(3)
v=u+3
s,p=(u+1)%3,(u-1)%3
spec=np.array(list(product(range(2),range(3),range(3),range(3))))
subs=[np.array(t) for k in range(1,n) for t in combinations(range(n),k)]
binary={k:np.array([t for t in product(range(2),repeat=k) if any(t)])
        for k in range(1,n+1)}
def signed(F):
    return F-((F@F>0)&(F==0)&~np.eye(F.shape[-1],dtype=bool)).astype(int)
def clear(z):
    f=[Fraction(float(x)).limit_denominator(100000) for x in z]
    d=lcm(*(x.denominator for x in f))
    return np.array([int(x*d) for x in f],dtype=object)
def blocked(A):
    k=len(A)
    if np.any(np.max(binary[k]@A,axis=1)<=0): return True
    z=linprog(np.zeros(k),A_ub=A.T,b_ub=np.zeros(k),A_eq=np.ones((1,k)),
              b_eq=[1],bounds=(0,None),method="highs")
    if z.success:
        y=clear(z.x)
        assert min(y)>=0 and max(y)>0 and max(y@A)<=0
        return True
    assert z.status==2
    z=linprog(np.ones(k),A_ub=-A,b_ub=-np.ones(k),bounds=(1,None),method="highs")
    assert z.success
    w=clear(z.x)
    assert min(w)>0 and min(A@w)>0
    return False

def roots(block):
    codes=np.array(block)
    F=np.zeros((len(block),n,n),dtype=int)
    F[:,u,u[s]]=F[:,v,v[s]]=1
    for i in u:
        c=spec[codes[:,i]]
        F[:,v[s[i]],u[i]]=c[:,0]
        F[:,u[i],v[p[i]]],F[:,v[p[i]],u[i]]=c[:,1]==1,c[:,1]==2
        F[:,u[i],6],F[:,6,u[i]]=c[:,2]==1,c[:,2]==2
        F[:,v[i],6],F[:,6,v[i]]=c[:,3]==1,c[:,3]==2
    R=F+F@F>0
    ok=np.ones(len(F),dtype=bool)
    for i in u:
        K=(F[:,v[i]]>0)&~R[:,u[i]]
        L=(F[:,:,u[i]]>0)&~R[:,:,v[i]]
        ok &= K[:,v[s[i]]]&L[:,u[p[i]]]&(K.sum(1)==1)&(L.sum(1)==1)
    F,codes=F[ok],codes[ok]
    if not len(F): return
    M=signed(F)
    free=M==-1
    free[:,u,v]=False
    Js=[]
    for mask in range(8):
        J=F.copy()
        J[:,u,v]+=[mask>>int(i)&1 for i in u]
        Js.append(J)
        for S in subs:
            if len(S)<3: continue
            X=J[:,S[:,None],S]
            ii=np.flatnonzero(np.all(X.sum(1)==1,axis=1)&np.all(X.sum(2)==1,axis=1))
            if len(ii):
                g,a,b=np.where((X[ii]@X[ii])>0)
                free[ii[g],S[a],S[b]]=False
    top=M+free
    ok=np.ones(len(F),dtype=bool)
    for A in (top,top.transpose(0,2,1)):
        ok &= ~np.any(np.max(binary[n]@A,axis=2)<=0,axis=1)
    for z in np.flatnonzero(ok):
        if blocked(top[z]) or blocked(top[z].T): continue
        cells=list(zip(*np.where(free[z])))
        for l in range(1,len(cells)+1):
            for P in combinations(cells,l):
                A=M[z].copy()
                for a,b in P: A[a,b]=0
                if not blocked(A) and not blocked(A.T):
                    yield tuple(codes[z]),[J[z].copy() for J in Js],P

def transfer(M,T,mc,tc):
    # mc[h] and tc[h] locate parameter h in the two matrices;
    # (-1,-1) means this old second vanished on the restriction.
    m,n=len(T),len(M)
    P=np.arange(m*n).reshape(m,n)
    Q=m*n+P
    N=2*m*n
    rows=[]
    for i in range(m):
        for j in range(n):
            r=np.zeros(N,dtype=np.int16)
            r[P[:,j]]=-T[i]
            r[Q[i]]=M[:,j]
            common=[]
            for (a,b),(c,d) in zip(mc,tc):
                if b==j and c==i:
                    common.append((Q[i,a],P[d,j]))
                elif b==j:
                    r[Q[i,a]]+=1
                # A target-only increase can only improve domination.
            for bits in product(range(2),repeat=len(common)):
                w=r.copy()
                for bit,(a,b) in zip(bits,common):
                    w[a]+=bit
                    w[b]-=bit
                rows.append(w)
    b=[0]*len(rows)+[-1]*m
    for i in range(m):
        r=np.zeros(N,dtype=np.int16)
        r[Q[i]]=-1
        rows.append(r)
    H=np.array(rows)
    z=linprog(np.ones(N),A_ub=H,b_ub=b,bounds=(0,None),method="highs")
    if not z.success:
        assert z.status==2
        return None
    h=clear(z.x)
    assert min(h)>=0 and min(h[Q].sum(1))>0
    assert max(H[:-m]@h)<=0
    return h[P],h[Q]

def attempt(code,Js,P):
    M=signed(Js[0])
    seen=set()
    for S in [np.arange(n)]+list(reversed(subs)):
        ix=np.ix_(S,S)
        for mask in ((7,1,2,4,3,5,6) if len(S)==n else range(8)):
            T=signed(Js[mask][ix])
            tc=[]
            for a,b in P:
                if a in S and b in S:
                    c,d=list(S).index(a),list(S).index(b)
                    if T[c,d]==-1:
                        tc.append((c,d))
                        continue
                tc.append((-1,-1))
            top=T.copy()
            for a,b in tc:
                if a>=0: top[a,b]+=1
            for revT in range(2):
                Z=T.T if revT else T
                cells=[(b,a) for a,b in tc] if revT else tc
                key=(Z.tobytes(),tuple(cells))
                if key in seen: continue
                seen.add(key)
                if blocked(top.T if revT else top): continue
                for revM in range(2):
                    B=M.T if revM else M
                    bc=[(b,a) for a,b in P] if revM else P
                    sol=transfer(B,Z,bc,cells)
                    if sol is not None:
                        return mask,S.tolist(),revM,revT,sol
    return None

it=(t for t in product(range(len(spec)),repeat=3)
    if t<=t[1:]+t[:1] and t<=t[2:]+t[:2])
cases=[]
while chunk:=list(islice(it,512)): cases.extend(roots(chunk))
print("candidate boxes",len(cases),flush=True)
cases.sort(key=lambda t:-len(t[2]))
solved={}
remaining=[]
stats=Counter()
for code,Js,P in cases:
    if any(c==code and set(P)<=set(A) for c,A in solved):
        stats["covered by larger certified box"]+=1
        continue
    z=attempt(code,Js,P)
    if z is None:
        remaining.append((list(map(int,code)),[(int(a),int(b)) for a,b in P]))
        continue
    mask,S,revM,revT,(X,Y)=z
    solved[code,P]=z
    stats["batch transfer" if len(S)==n else "proper transfer"]+=1
    if sum(stats.values())==1:
        print("first uniform certificate",code,P,mask,S,revM,revT,
              "P",X.tolist(),"Q",Y.tolist(),flush=True)
print(dict(stats))
print("boxes without a single uniform transfer:",len(remaining))
print("first remaining:",remaining[:8])
```
