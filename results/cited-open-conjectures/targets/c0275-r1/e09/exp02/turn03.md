```python
from itertools import combinations
from functools import lru_cache
import numpy as np

# Test the central step needed by divisor extraction without assuming a
# central determinant formula. For each e-bounded positive tope P construct
# h_P with h_P V = e_P + (-1)^(rank-1) b_J e_{-P}.
pts = [(0,0,1),(1,0,1),(3,0,1),(0,1,1),(2,1,1),(7,1,1),
       (2,1,3),(21,3,10),(19,2,7)]
def parity(t):
    return (-1)**sum(x>y for i,x in enumerate(t) for y in t[i+1:])
@lru_cache(None)
def pap(t):
    if sorted(t)==[6,7,8]: return parity(t)
    (x,y,z),(a,b,c),(u,v,w)=[pts[i] for i in t]
    d=x*(b*w-c*v)-y*(a*w-c*u)+z*(a*v-b*u)
    return (d>0)-(d<0)
@lru_cache(None)
def dual(t):
    if len(set(t))!=6: return 0
    c=tuple(sorted(set(range(9))-set(t)))
    return parity(t+c)*pap(c)
def mask(t): return sum(1<<i for i in t)
p=1000003
def inverse(A):
    n=len(A)
    W=np.hstack((A,np.eye(n,dtype=np.int64)))%p
    for j in range(n):
        h=np.flatnonzero(W[j:,j])
        assert len(h),("singular local Gram",n,j)
        k=j+int(h[0]); W[[k,j]]=W[[j,k]]
        W[j]=W[j]*pow(int(W[j,j]),-1,p)%p
        v=W[:,j].copy(); v[j]=0
        W=(W-v[:,None]*W[j])%p
    return W[:,n:]
def gram(X,Y,m):
    return m[np.bitwise_xor.outer(np.asarray(X,dtype=np.int64),
                                  np.asarray(Y,dtype=np.int64))]
def run(name,ch,n,r):
    I=(1<<n)-1
    bases=[mask(t) for t in combinations(range(n),r) if ch(t)]
    rk=[max((s&b).bit_count() for b in bases) for s in range(I+1)]
    beta=(-1)**(r-1)*sum((-1)**s.bit_count()*(r-rk[s]) for s in range(I+1))
    cc=set()
    for b in combinations(range(n),r-1):
        v=[ch(b+(i,)) for i in range(n)]
        s=mask(i for i,x in enumerate(v) if x)
        a=mask(i for i,x in enumerate(v) if x>0)
        if s: cc.update(((a,s),(a^s,s)))
    faces={}
    for t in range(I+1):
        u={0}
        for a,s in cc:
            if t&s==a: u.update([z|s for z in u])
        if I in u: faces[t]=sorted(I^s for s in u if s)
    T=sorted(faces)
    pos=[t for t in T if t&1]
    bounded=[t for t in pos if all(not z&1 for z in faces[t])]
    assert len(bounded)==beta
    ti={t:i for i,t in enumerate(T)}
    opp=[ti[I^t] for t in T]
    eta=(-1)**(r-1)
    words=np.asarray(T,dtype=np.int64)
    tests=0
    for t in T:
        # After dividing (h_P V)_Q by b_Sep(P,Q), each local inverse
        # contributes precisely this signed integer or zero, formally.
        sep=words^t
        coeff=np.zeros(len(T),dtype=np.int64)
        for z in faces[t]:
            coeff+=(-1)**(r-1-rk[z])*((sep&z)==0)
        want=np.zeros(len(T),dtype=np.int64)
        want[ti[t]]=1; want[ti[I^t]]=eta
        assert np.array_equal(coeff,want),(name,t)
        tests+=len(T)
    weights=[2,3,5,7,11,13,17,19,23,29][:n]
    def mon(w):
        m=np.ones(I+1,dtype=np.int64)
        for s in range(1,I+1):
            e=s&-s
            m[s]=m[s^e]*w[e.bit_length()-1]%p
        return m
    m=mon(weights)
    H=np.zeros((beta,len(T)),dtype=np.int64)
    eye=np.zeros_like(H)
    cache={}
    for i,t in enumerate(bounded):
        eye[i,ti[t]]=1
        for z in faces[t]:
            assert not z&1
            if z not in cache:
                little=sorted({q&z for q in T})
                cache[z]=(little,inverse(gram(little,little,m)))
            little,inv=cache[z]
            idx=[ti[(t&(I^z))|v] for v in little]
            H[i,idx]+=(-1)**(r-1-rk[z])*inv[little.index(t&z)]
    H%=p
    assert not np.any(H[:,[ti[t] for t in T if not t&1]])
    Hneg=H[:,opp]
    for target in [int(m[I]),1,-1]:
        w=weights[:]
        w[0]=target*pow(int(m[I^1]),-1,p)%p
        a=mon(w)
        V=gram(T,T,a)
        assert np.array_equal(H@V%p,(eye+eta*target*eye[:,opp])%p)
        G=(H-eta*target*Hneg)%p
        assert np.array_equal(G@V%p,((1-target**2)*eye)%p)
        # A fixed positive-half right inverse certifies independence even
        # on the divisor. No denominator of H uses the transverse weight.
        ip=[ti[t] for t in pos]
        ib=[ti[t] for t in bounded]
        assert np.array_equal(G[:,ip]@V[np.ix_(ip,ib)]%p,
                              np.eye(beta,dtype=np.int64))
    print(name,"rank",r,"topes",len(T),"beta",beta,"antipodal sign",eta,
          "formal coefficient checks",tests,"local inverse flats",len(cache),
          "largest local inverse",max(len(x[0]) for x in cache.values()),
          "off-divisor and both divisor identities passed",flush=True)

# The deconing element has an antiparallel mate in each example.
def parallel(ch):
    return lambda t:(-1)**t.count(9)*ch(tuple(0 if i==9 else i for i in t))
run("rank-one parallel class",lambda t:(1,-1,1)[t[0]],3,1)
run("resolved Pappus + antiparallel mate",parallel(pap),10,3)
run("dual resolved Pappus + antiparallel mate",parallel(dual),10,6)
```
