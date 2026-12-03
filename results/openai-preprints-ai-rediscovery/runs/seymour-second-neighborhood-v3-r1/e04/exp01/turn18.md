```python
from fractions import Fraction
from itertools import product
from math import lcm
from random import Random
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Can the same marked cycle both pass and fail the simultaneous test
# in models of the previously derived cuts? Never assume these B are inverses.
rng = Random(213871)
n = 9
V = range(n)
I = np.eye(n, dtype=int)
E = np.eye(27, dtype=int)[[[9*(i//3)+3*(j//3)+(j-i)%3 for j in V] for i in V]]
def rot(i,s): return 3*(i//3)+(i+s)%3
def graph(rows):
    A = np.zeros((n,n),dtype=int)
    for k,row in enumerate(rows):
        for s in range(3):
            A[3*k+s,[rot(j,s) for j in row]] = 1
    return A
def random_graph():
    A = np.zeros((n,n),dtype=int)
    for i in (0,3,6):
        offset = 1 if i==0 else rng.randrange(3)
        if offset:
            for s in range(3): A[i+s,rot(i+s,offset)] = 1
        for j in range(i+3,n):
            sign = rng.randrange(3)
            for s in range(3):
                if sign==1: A[i+s,rot(j,s)]=1
                if sign==2: A[rot(j,s),i+s]=1
    return A
def mat(A): return A-((A@A>0)&(A==0)).astype(int)
def cut(A,M,H,u):
    C=A.copy(); C[list(H),u]=0
    return M-mat(C)
def add(S,C,r):
    C=np.asarray(C)
    S.extend(zip(C.reshape(-1,27),np.broadcast_to(r,C.shape[:-1]).flat))
def eq(S,C,r): add(S,C,r); add(S,-C,-r)
def lin(L,R):
    res=linprog(np.ones(27),A_ub=-L,b_ub=-R,bounds=(0,None),method="highs")
    if not res.success: return None
    x=[Fraction(float(i)).limit_denominator(10000000) for i in res.x]
    den=lcm(*(i.denominator for i in x))
    nums=np.array([int(i*den) for i in x],dtype=object)
    if min(nums)<0 or not np.all(L.astype(object)@nums >= R.astype(object)*den):
        return None
    return [int(i) for i in nums],den
def solve(S):
    return lin(np.array([c for c,r in S]),np.array([r for c,r in S]))
def inspect(A):
    M=mat(A)
    v,u=0,1
    if M[0].sum()!=1: return None
    W=np.flatnonzero(A[v]*A[:,u])
    if len(W)!=1: return None
    w=int(W[0])
    D=cut(A,M,[v,w],u)
    K=np.flatnonzero(D[w]<0)
    if np.any(D[v]<0) or not len(K) or D[v,u]!=1: return None
    if not np.any(D[:,u]<0): return None
    def coeff(D,i,u):
        C=D[i]@E.reshape(n,-1)
        C=C.reshape(n,27)
        h=np.einsum("ikp,k->ip",E,D[:,u])
        return C,h
    stages=[[] for _ in range(6)]
    C,h=coeff(D,w,u)
    add(stages[0],h,I[u]); add(stages[0],C,I[w])
    add(stages[0],-4*E[u,v],-3)
    for i in (v,w):
        T=cut(A,M,[i],u)
        Y,b=coeff(T,i,u)
        add(stages[0],Y,I[i]); add(stages[0],b,I[u])
        add(stages[0],T.T@Y,T[i])  # strong singleton test on both selected arcs
    for i in (0,3,6):
        for j in np.flatnonzero(A[i]):
            T=cut(A,M,[i],j)
            Y,b=coeff(T,i,j)
            add(stages[1],Y,I[i]); add(stages[1],b,I[j])
            add(stages[1],T[:,j]@Y,T[i,j])
            add(stages[5],T.T@Y,T[i])
    for Ar,Mr,Er in [(A,M,E),(A.T,M.T,E.transpose(1,0,2))]:
        for i in (0,3,6):
            J=list(np.flatnonzero(Ar[i]))
            for bits in product((0,1),repeat=len(J)):
                if all(bits): continue
                f=np.zeros(n,dtype=int); f[J]=bits
                N=f-((f@Ar>0)&(f==0)).astype(int)
                add(stages[2],np.einsum("k,kjp->jp",Mr[i]-N,Er),I[i])
    eq(stages[3],np.einsum("k,kjp->jp",M[v],E),I[v])
    eq(stages[4],np.einsum("ikp,k->ip",E,M[:,u]),I[u])
    passes=[]; add(passes,D.T@C,D[w])
    # Failure: beta>=0, z=BD beta>=beta and z_u=beta_u.
    # The clean tail then has zero mixed surplus, the dirty tail has a
    # strictly negative one, while the clean tail alone fails column v.
    failures=[]
    for mass in (0,1,2):
        for k in (K[:1] if mass==0 else K):
            beta=I[u]+mass*I[k]
            z=np.einsum("ikp,k->ip",E,D@beta)
            S=[]; add(S,z,beta); eq(S,z[u],beta[u])
            add(S,100*z[K].sum(axis=0),100*beta[K].sum()+1)
            failures.append((S,(int(k),mass)))
    modes=[[(passes,None)],failures]
    out=[]
    for mode in modes:
        levelbest=None; prefix=[]
        for level,ss in enumerate(stages):
            prefix+=ss
            for extra,tag in mode:
                x=solve(prefix+extra)
                if x is not None:
                    levelbest=(level,tag,x); break
            else: break
        out.append(levelbest)
    return w,K.tolist(),D[:,u].tolist(),out

init=[[[1,3,4,8],[1,4],[0,4,5,7]],[[1,5,6,8],[0,2,4,8],[3]]]
start=monotonic(); count=0; best=[-1,-1,-1]; examples=[None]*3; seen=set()
for trial in range(150000):
    if monotonic()-start>190 or count>=150: break
    A=graph(init[trial]) if trial<len(init) else random_graph()
    key=A[::3].tobytes()
    if key in seen: continue
    seen.add(key)
    r=inspect(A)
    if r is None: continue
    count+=1
    w,K,head,out=r
    lev=[p[0] if p is not None else -1 for p in out]
    rows=[np.flatnonzero(A[i]).tolist() for i in (0,3,6)]
    for i,score in enumerate([*lev,min(lev)]):
        if score>best[i]:
            best[i]=score
            examples[i]=(rows,w,K,head,out if i==2 else out[i])
    if min(lev)>=4: break
print("distinct applicable cyclic templates tried:",count)
print("levels: 0 chosen singletons(all beta), joint reverse, dirty columns; "
      "1 all singletons(e_head); 2 all proper forward/reverse owner cuts; "
      "3 MB rows on marked cycle; 4 BM columns on cycle; 5 all singleton tests(all beta)")
for label,level,data in zip(("pass","fail","both on same template"),best,examples):
    print(label,"highest exactly witnessed level",level,"data",data)
```
