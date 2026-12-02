```python
import math
from functools import lru_cache
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form
from scipy.optimize import linprog
from scipy.linalg import lstsq

# Rebuild from definitions; no files or state from earlier runs are needed.
exc = {6:[18], 7:[18,20,24,30], 8:[16,18,20,21,22,24,26,28,30,36,42],
       9:[15,16,18,20,22,24,30], 10:[14,15,16,18,20,21,22,24,26,28,30,36,42],
       11:[14,15,16,18,20,22,24,30]}
sz, ch = [], []
def forests(m, lo=0):
    if not m:
        yield ()
    for i in range(lo,len(sz)):
        if sz[i]>m: break
        for t in forests(m-sz[i],i): yield (i,)+t
for s in range(1,8):
    layer = list(forests(s-1))
    ch.extend(layer)
    sz.extend([s]*len(layer))
assert len(sz)==85
o=np.array([1],dtype=object)
z=o*0
def add(a,b):
    v=np.zeros(max(len(a),len(b)),dtype=object)
    v[:len(a)]+=a
    v[:len(b)]+=b
    return v
def sh(a,i): return np.pad(a,(i,0))
mul=np.convolve
@lru_cache(None)
def D(i): return o if not i else add(D(i-1),-sh(D(i-1),i))
@lru_cache(None)
def G(n,i):
    return o if i==0 or i==n else add(G(n-1,i-1),sh(G(n-1,i),i))
W=[]
for s,c in zip(sz,ch):
    a=[o]
    for v in c:
        b=[z]*(len(a)+len(W[v])-1)
        for i,ai in enumerate(a):
            for j,wj in enumerate(W[v]):
                b[i+j]=add(b[i+j],mul(G(i+j,i),mul(ai,wj)))
        a=b
    b=z
    for i,ai in enumerate(a):
        b=add(b,mul(ai,mul(G(s,i),D(s-i-1))))
    W.append(a+[-b])

def mat(a): return sp.Matrix(a.tolist())
def arr(a): return np.array(a.tolist(),dtype=object)
def prim(a):
    for j in range(a.shape[1]):
        g=math.gcd(*map(int,a[:,j]))
        if g>1: a[:,j]//=g
    return a
def ker(a):
    red,den,pp=mat(a).to_DM().rref_den()
    free=[j for j in range(a.shape[1]) if j not in pp]
    v=np.zeros((a.shape[1],len(free)),dtype=object)
    red=red.to_list()
    for t,j in enumerate(free):
        v[j,t]=int(den)
        for i,p in enumerate(pp): v[p,t]=-int(red[i][j])
    return prim(v),free
def rem(a,r):
    f=list(reversed(sp.cyclotomic_poly(r,sp.Symbol("x"),polys=True).all_coeffs()))
    h=len(f)-1
    nz=[(i,int(val)) for i,val in enumerate(f[:-1]) if val]
    b=a.copy()
    for j in range(len(b)-1,h-1,-1):
        for i,c in nz: b[j-h+i]-=c*b[j]
    return b[:h]
def common(M):
    den=math.lcm(*(int(v.q) for v in M))
    return np.array((M*den).tolist(),dtype=object).astype(object),den
def ints(a):
    return np.array([[int(v) for v in row] for row in a],dtype=object)

def characters(A,K,I):
    # J is the rational systematic parametrization d=J*x, x=d[I].
    K0=mat(K)
    diag=[K0[i,t] for t,i in enumerate(I)]
    assert K0[I,:]==sp.diag(*diag)
    J=K0*sp.diag(*[1/v for v in diag])
    Q=(mat(A)*J).to_DM().rref()[0].to_Matrix()
    h=sum(not Q[i,:].is_zero_matrix for i in range(Q.rows))
    Q=Q[:h,:]
    piv=[next(j for j in range(Q.cols) if Q[i,j]) for i in range(h)]
    free=[j for j in range(Q.cols) if j not in piv]
    # New parameters are (Q*x, x_free). In these coordinates the
    # ambient integer coordinate forms generate the columns of B.T.
    V=J[:,piv]
    B=V.row_join(J[:,free]-V*Q[:,free])
    scale=math.lcm(*(int(t.q) for t in B))
    B=B*scale
    # Rightmost minor is nonsingular; this keeps the HNF small.
    order=[i for i in range(len(sz)) if i not in I]+[I[j] for j in piv+free]
    H=hermite_normal_form(B[order,:].T)
    assert H[h:,:h].is_zero_matrix
    F=H[:h,:h].T*Q/scale
    fn,L=common(F)
    fn=ints(fn)
    fn=ints(arr(mat(fn).lll()))
    jn,T=common(J)
    return ints(jn),T,fn,L

def prune(A,K,I,mass):
    J,T,F,L=characters(A,K,I)
    h,m=F.shape
    weights=np.array(sz,dtype=object)
    b=(J*weights[:,None]).T
    bf=np.array(b,dtype=float)/T
    ff=np.array(F,dtype=float)/L
    lifts=lstsq(bf,ff.T,cond=1e-14)[0].T
    scale=2**32/max(1e-20,np.linalg.norm(lifts,axis=1).max())
    a=sp.Matrix([[int(round(c*scale)) for c in row] for row in lifts])
    _,u=a.row_join(sp.eye(h)).lll_transform()
    F=ints(arr(u*mat(F)))
    ff=np.array(F,dtype=float)/L
    lifts=lstsq(bf,ff.T,cond=1e-14)[0].T
    pending=list(np.argsort(np.linalg.norm(lifts,axis=1)))
    killed=[]
    last={}
    ns=len(sz)
    # Search for small representatives of integral characters. Only the
    # subsequent exact spread bound, never the numerical LP, excludes d.
    Aub=np.zeros((2*ns,ns+1))
    Aub[:ns,:ns]=np.eye(ns)
    Aub[ns:,:ns]=-np.eye(ns)
    Aub[:,-1]=-1
    while pending:
        changed=False
        for j in pending[:]:
            q=len(killed)
            eq=np.column_stack([bf,np.zeros(m),ff[killed,:].T])
            sol=linprog([0]*ns+[1]+[0]*q,
                        A_ub=np.pad(Aub,((0,0),(0,q))),b_ub=np.zeros(2*ns),
                        A_eq=eq,b_eq=ff[j],bounds=[(None,None)]*(ns+1+q),
                        method="highs")
            if not sol.success:
                last[j]="LP unavailable"
                continue
            scale=10**12
            y=np.array([int(round(v*scale)) for v in sol.x[:ns]],dtype=object)
            beta=np.array([int(round(v*scale)) for v in sol.x[ns+1:]],dtype=object)
            correction=scale*T*F[j]-L*(b@y)
            if q: correction-=T*(F[killed].T@beta)
            # Exact representative on d, divided by branch size, with
            # denominator 420*scale*T*L. J[I,:]=Id ensures the correction.
            g=420*T*L*y
            for t,i in enumerate(I): g[i]+=correction[t]*(420//sz[i])
            num=mass*(max(g)-min(g))
            den=420*scale*T*L
            last[j]=round(float(sp.Rational(num,den)),5)
            if num<den:
                killed.append(j)
                pending.remove(j)
                changed=True
        if not changed: break
    return h,len(killed),[last[j] for j in pending]

H=[[z] for c in ch]
E,I=ker(np.array([sz],dtype=object))
unresolved=[]
for k in range(1,13):
    deg=k*(k-1)//2
    A=np.zeros((deg+1,len(sz)),dtype=object)
    for u,s in enumerate(sz):
        b=k*W[u][k] if k<=s else z
        for i in range(1,min(k-1,s)+1):
            b=add(b,-mul(G(k,i),mul(W[u][i],H[u][k-i])))
        assert not any(b[deg+1:])
        H[u].append(b)
        A[:min(deg+1,len(b)),u]=b[:deg+1]
    Q=A@E
    Z,free=ker(Q)
    for r in exc.get(k,[]):
        Zr,fr=ker(rem(Q,r))
        K=prim(E@Zr)
        idx=[I[j] for j in fr]
        h,killed,left=prune(A,K,idx,k+r-1)
        print("k,n, quotient rank, proved zero, unresolved mass bounds:",
              k,k+r,h,killed,left,flush=True)
        if left: unresolved.append((k,k+r,h-killed))
    E=prim(E@Z)
    I=[I[j] for j in free]
    assert len(I)==[84,83,82,81,78,74,66,56,41,29,13,1,0][k]
print("UNRESOLVED:",unresolved,flush=True)
```
