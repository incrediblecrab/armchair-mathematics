```python
from math import comb, prod, lcm
from fractions import Fraction
from itertools import permutations
import numpy as np

# Couple two masses in the SAME word: T deletes z-w uniformly chosen labelled
# units and remembers the three sorted remaining pair totals. P=D^{-1}K splits
# each pair total uniformly. Equivalently, choose an independent uniform bias
# per pair and toss each unit with that bias. Hence splitting commutes with
# deletion, P_z T = T P_w, even after re-pairing. On the support of T,
# D_z/D_w >= 1+(z-w)/(w+1). This works for both a switch and a repeat.
def data(z):
    Q=[(a,b,z-a-b) for a in range(z//3+1) for b in range(a,(z-a)//2+1)]
    idx={q:i for i,q in enumerate(Q)}
    K=np.zeros((len(Q),len(Q)),object)
    X=np.zeros((len(Q),z+1),object)
    C,M=X.copy(),X.copy()
    for i,(a,b,c) in enumerate(Q):
        for u in range(a+1):
            for v in range(b+1):
                for w in range(c+1):
                    X[i,u+v+w]+=1
                    K[i,idx[tuple(sorted((u+b-v,v+c-w,w+a-u)))]]+=1
        orders=set(permutations((a,b,c)))
        C[i]=len(orders)*X[i]
        for x,y,t in orders:
            M[i,x:x+t+1]+=(x+1)*(y+1)
    J=C.sum(axis=1)
    D=K.sum(axis=1)
    assert np.array_equal(J,M.sum(axis=1)) and sum(J)==comb(z+5,5)
    assert X.min()>=1 and X.max()<=(z+1)**2
    return Q,K,D,X,C,M,J

IMAX=8
ds=[data(2*i) for i in range(IMAX+1)]
for i in range(1,IMAX+1):
    z=2*i
    Q,K,D,X,C,M,J=ds[i]
    for j in range(i):
        w=2*j
        R,A,B,_,_,_,V=ds[j]
        ix={q:a for a,q in enumerate(R)}
        T=np.zeros((len(Q),len(R)),object)
        for t,(a,b,c) in enumerate(Q):
            for h in range(min(w,a)+1):
                for l in range(max(0,w-h-c),min(w-h,b)+1):
                    v=w-h-l
                    T[t,ix[tuple(sorted((h,l,v)))]]+=comb(a,h)*comb(b,l)*comb(c,v)
        m=lcm(*map(int,B))
        assert np.all(T.sum(axis=1)==comb(z,w))
        assert np.array_equal(m*(K@T),D[:,None]*(T@((m//B)[:,None]*A)))
        assert np.all(((w+1)*D[:,None]-(z+1)*B[None,:])*T>=0)
        assert np.array_equal(comb(w+5,5)*(J@T),comb(z,w)*comb(z+5,5)*V)
print("Deletion identities verified for every pair of even masses 0..16.",flush=True)

# For W the n-1 transitions and S_z=J_z W_z 1, hub closure counts obey
# S_z <= L(z/2) <= max(X_z)*S_z.  J_z/sum(J_z) is the marginal of a
# uniform six-composition, which deletes to the corresponding uniform marginal.
# Therefore L(j)/L(i) <= max(X_2j)*C_2j/C_2i*((2j+1)/(2i+1))^(n-1),
# C_z=binom(z+5,5). Compare all negative terms in the gamma inversion.
def tail(i):
    Z=comb(2*i+5,5)
    js=list(range(i-1,-1,-2))
    def passes(n):
        x=6*n+9
        if any((x+6)**(i-j)*(2*j+1)>x**(i-j)*(2*i+1) for j in js):
            return False
        return sum(x**(i-j)*(int(ds[j][3].max()) if j<=IMAX else (2*j+1)**2)
                   *comb(2*j+5,5)*(2*j+1)**(n-1) for j in js)<Z*(2*i+1)**(n-1)
    a=b=max(1,(2*i)//3)
    while not passes(b):
        b*=2
    while a<b:
        m=(a+b)//2
        if passes(m):
            b=m
        else:
            a=m+1
    return a
tails=[None]+[tail(i) for i in range(1,33)]
print("All-word positive tails: i=1..32, first sufficient n:",tails[1:],flush=True)

# Sharpen finite-length bounds by conditioning on the total number of switches.
# Keep C/M separate at closure. For fixed n,b every word is enclosed, without
# using the same extremizing word at different masses.
N=max(tails[1:IMAX+1])-1
bounds={}
for j,(_,K,D,X,C,M,_) in enumerate(ds):
    prev=[(X,X)]
    for n in range(1,N+1):
        for b,(lo,hi) in enumerate(prev):
            bounds[j,n,b]=(int((C*lo).sum()),int((C*hi).sum()),
                            int((M*lo).sum()),int((M*hi).sum()))
        if n==N:
            break
        nxt=[None]*(n+1)
        for b,(lo,hi) in enumerate(prev):
            l,u=D[:,None]*lo,D[:,None]*hi
            if nxt[b] is not None:
                ll,uu=nxt[b]
                l,u=np.minimum(l,ll),np.maximum(u,uu)
            nxt[b]=(l,u)
            nxt[b+1]=(K@lo,K@hi)
        prev=nxt
for i in range(1,IMAX+1):
    miss=[]
    for n in range(13,tails[i]):
        d,s=4+3*n,2+3*n
        A=[(-1)**l*sum(comb(d+2,a)*comb(s-2*i+l-a,l-a) for a in range(l+1))
           for l in range(i+1)]
        for b in range(n):
            for e in (0,2):
                v=sum(a*bounds[i-l,n,b][e+int(a<0)] for l,a in enumerate(A))
                if v<=0:
                    miss.append((n,b,"CM"[e//2]))
    print("i",i,"unresolved (length,switch-count,closure) groups after exact n<=12 and tail:",
          len(miss),"length range",(min(x[0] for x in miss),max(x[0] for x in miss)) if miss else None,
          "first groups",miss[:6],flush=True)
```
