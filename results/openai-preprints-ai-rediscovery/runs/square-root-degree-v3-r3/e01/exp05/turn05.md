```python
import math, time
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import product, combinations_with_replacement
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, eye, hstack

@lru_cache(None)
def component(b,h,mode):
    if mode == 's':
        symbols = list(range(b+1))
        weight = symbols
        flip = symbols[::-1]
        V = np.array([[sum((-1)**i*math.comb(r,i)*math.comb(b-r,j-i)
                           for i in range(max(0,j-b+r),min(j,r)+1))
                       for j in symbols] for r in symbols], dtype=np.int64)
    else:
        mask = (1<<b)-1
        necklace = [min(((x<<j)|(x>>(b-j)))&mask for j in range(b)) for x in range(mask+1)]
        reps = sorted(set(necklace))
        ix = [reps.index(k) for k in necklace]
        symbols = list(range(len(reps)))
        weight = [x.bit_count() for x in reps]
        flip = [ix[mask^x] for x in reps]
        V = np.zeros((len(reps),len(reps)),dtype=np.int64)
        for i,s in enumerate(reps):
            for x,j in enumerate(ix):
                V[i,j] += (-1)**((s&x).bit_count()%2)
    states = list(combinations_with_replacement(symbols,h))
    index = {s:i for i,s in enumerate(states)}
    cols = list(product(symbols,repeat=h))
    ind = [index[tuple(sorted(c))] for c in cols]
    ca = np.array(cols)
    W = np.array([np.bincount(ind,weights=V[np.array(s),ca].prod(axis=1),
                              minlength=len(states)) for s in states],dtype=np.int64)
    return (W,np.array([sum(weight[i] for i in s) for s in states]),
            np.array([index[tuple(sorted(flip[i] for i in s))] for s in states]))

def table(groups,d):
    W=np.ones((1,1),dtype=np.int64); j=np.array([0]); cp=np.array([0])
    for g in groups:
        V,l,c=component(*g)
        W=np.kron(W,V); j=np.add.outer(j,l).ravel()
        cp=(cp[:,None]*len(c)+c).ravel()
    n=sum(b*h for b,h,_ in groups); pos=np.flatnonzero(2*j<n)
    w=2*W[0,pos]*(n-2*j[pos])
    A=W[np.ix_(np.flatnonzero((j>d)&(j%2==1)),pos)]
    return n,w,A,pos,cp,j,W

def symmetric_certificate(n,d):
    _,w,A,*_=table(((n,1,'s'),),d)
    lp=linprog(-w,A_eq=A,b_eq=np.zeros(len(A)),bounds=(-1,1),method='highs-ds')
    assert lp.success
    y=[Fraction(float(x)).limit_denominator(10**6) for x in lp.eqlin.marginals]
    v=[int(w[i])+sum(t*int(a) for t,a in zip(y,A[:,i])) for i in range(len(w))]
    U=sum(map(abs,v))/(1<<n)
    print("unrestricted bounded cube",n,d,"exact upper",U,
          "dual in increasing forbidden odd degrees",list(map(str,y)),flush=True)
    # For antipodal Boolean tables, 2^(d-1) times each coefficient is integral,
    # and its sum at each odd level is even (sum the even-order Mobius congruences
    # in descending order). Transitivity makes the singleton aggregate divisible by n.
    B=1<<(d-1)
    cand=[q for q in range(math.isqrt(d*B*B)+1,math.floor(B*U)+1)
          if q%2==0 and q%n==0]
    print("transitive antipodal possible scaled singleton sums",cand,flush=True)

# Affine binary necessary conditions for t=1-2b, A t=0. A mask's low
# bit is its additive phase; the other bits specify free binary parameters.
def masks(A):
    r,m=A.shape
    if np.any(A.sum(axis=1)%2): return None
    mod=1<<27
    H=np.column_stack((A,A.sum(axis=1)//2))%mod
    piv=[]; free=set(range(m))
    for i in range(r):
        while mod>1:
            rr,cc=np.nonzero(H[i:,:m]&1)
            if len(rr): break
            if np.any(H[i:,m]&1): return None
            H[i:]//=2; mod//=2
        if mod==1: break
        k=i+int(rr[0]); c=int(cc[0])
        H[[i,k]]=H[[k,i]]
        row=(H[i]*pow(int(H[i,c]),-1,mod))%mod
        piv.append((c,np.flatnonzero(row[:m]&1),int(row[m]&1)))
        free.remove(c)
        H[i+1:]=(H[i+1:]-H[i+1:,c,None]*row)%mod
    z=[0]*m
    for i,c in enumerate(sorted(free)): z[c]=2<<i
    for c,inds,phase in reversed(piv):
        z[c]=phase^reduce(int.__xor__,(z[j] for j in inds if j!=c),0)
    return z

def impose(z,eqs):
    basis={}
    for v in eqs:
        while v>1:
            k=v.bit_length()-1
            if k not in basis:
                basis[k]=v; break
            v ^= basis[k]
        else:
            if v: return None
    for k,row in sorted(basis.items(),reverse=True):
        flag=1<<k
        z=[v^row if v&flag else v for v in z]
    return z

class Hit(Exception): pass

def search(groups,d,budget,global_deadline):
    deadline=min(time.monotonic()+budget,global_deadline)
    n,w,A,pos,cp,layers,W=table(groups,d)
    A=A//np.gcd.reduce(abs(A),axis=1)[:,None]
    F=np.vstack((w,A))
    B=1<<(d-1)
    step=2*((1<<n)//B)
    target=step*(1+math.isqrt(d*B*B)//2)
    Q=1<<15; penalty=1<<16
    assert Q*(int(abs(w).sum())+(penalty+1)*int(abs(A).sum())) < 2**61
    z0=masks(A)
    nodes=lps=0
    def dfs(z,y):
        nonlocal nodes,lps
        if time.monotonic()>deadline: raise TimeoutError
        if z is None: return
        nodes+=1
        us=list(dict.fromkeys([0]+[v>>1 for v in z]))
        ui={u:i for i,u in enumerate(us)}
        ix=np.array([ui[v>>1] for v in z])
        phase=np.array([1-2*(v&1) for v in z],dtype=np.int64)
        G=np.zeros((len(us),len(F)),dtype=np.int64)
        np.add.at(G,ix,F.T*phase[:,None])
        G=G.T.copy()
        ww=G[0]; D=G[1:]; a=D[:,1:]; a0=D[:,0]
        if len(us)==1:
            if ww[0]>=target and not np.any(a0): raise Hit(phase)
            return
        mag=abs(a); lim=mag.sum(axis=1)
        if np.any(abs(a0)>lim): return
        gcd=np.gcd.reduce(mag,axis=1)
        if np.any(D.sum(axis=1)%np.maximum(1,2*gcd)): return
        # The node's objective has both the granularity congruence T=0 mod step
        # and the signed-column-sum congruence T=sum(ww) mod 2*gcd(ww_free).
        m=2*int(np.gcd.reduce(abs(ww[1:])))
        ws=int(ww.sum())
        if m:
            h=math.gcd(m,step)
            if ws%h: return
            s=step//h
            rem=ws+m*(((-ws//h)*pow(m//h,-1,s))%s)
            goal=target+(rem-target)%(m*s)
        else:
            if ws<target or ws%step: return
            goal=ws
        fixes=set()
        for sense in (1,-1):
            I,J=np.nonzero(2*mag>(lim+sense*a0)[:,None])
            for i,j in zip(I,J):
                fixes.add((us[j+1]<<1)|int(sense*a[i,j]<0))
        def dual(y):
            v=Q*ww+y@D
            gap=int(v[0])+int(abs(v[1:]).sum())-Q*goal
            if gap<0: return False
            for j in np.flatnonzero(2*abs(v[1:])>gap)+1:
                fixes.add((us[j]<<1)|int(v[j]<0))
            return True
        if not dual(y): return
        if fixes:
            dfs(impose(z,fixes),y); return
        active=lim!=0
        H=a[active]
        if len(H):
            L=eye(len(H),format='csr')
            mat=hstack([csr_matrix(H),L,-L],format='csr')
            c=np.r_[-ww[1:],np.full(2*len(H),penalty)]
            lps+=1
            sol=linprog(c,A_eq=mat,b_eq=-a0[active],
                        bounds=[(-1,1)]*(len(us)-1)+[(0,None)]*(2*len(H)),
                        method='highs-ds', options={'time_limit':max(.05,deadline-time.monotonic())})
            if sol.status==1: raise TimeoutError
            assert sol.success,sol.message
            y=np.zeros(len(A),dtype=np.int64)
            y[active]=np.rint(Q*np.clip(sol.eqlin.marginals,-penalty,penalty)).astype(np.int64)
            if not dual(y): return
            if fixes:
                dfs(impose(z,fixes),y); return
            x=sol.x[:len(us)-1]
        else:
            x=np.sign(ww[1:])
        t=np.r_[1,np.where(x>=0,1,-1)]
        if ww@t>=target and not np.any(D@t):
            raise Hit(phase*t[ix])
        score=(1.01-np.minimum(abs(x),1))*(0.15+abs(ww[1:])/max(1,int(abs(ww[1:]).max())))
        j=1+int(np.argmax(score)); p=int(t[j]<0)
        for b in (p,1-p): dfs(impose(z,[(us[j]<<1)|b]),y)
    try:
        dfs(z0,np.zeros(len(A),dtype=np.int64))
        label="EXACT EXCLUSION"
    except TimeoutError:
        label="OPEN"
    except Hit as hit:
        t=hit.args[0]
        f=np.zeros(len(cp),dtype=np.int64); f[pos]=t; f[cp[pos]]=-t
        coeff=W@f
        deg=int(layers[coeff!=0].max())
        T=int((W[0,layers==1]*coeff[layers==1]).sum())
        assert coeff[0]==0 and np.all(abs(f)==1) and deg<=d and T>=target and T*T>deg*4**n
        print("HIT",groups,"degree",deg,"T",T,"negative positive-half orbit indices",
              list(map(int,pos[t<0])),flush=True)
        return "HIT"
    print(n,d,groups,"columns",len(w),label,"nodes",nodes,"LPs",lps,flush=True)
    return label

for n,d in [(13,5),(15,7),(17,5),(19,9)]:
    symmetric_certificate(n,d)

def S(*pairs): return tuple((b,h,'s') for b,h in pairs)
cases=[
 S((2,9),(1,1)), S((9,2),(1,1)), S((3,6),(1,1)), S((6,3),(1,1)),
 S((4,4),(3,1)), S((5,3),(4,1)), S((7,2),(5,1)), S((2,6),(7,1)),
 S((4,3),(7,1)), S((3,4),(7,1)), S((5,2),(3,3)),
 S((6,2),(6,1),(1,1)), S((5,2),(5,1),(4,1)), S((7,1),(7,1),(5,1)),
 S((8,1),(6,1),(5,1)), S((9,1),(6,1),(4,1)), S((3,1),(3,5),(1,1)),
 S((3,2),(3,4),(1,1)), S((2,6),(2,3),(1,1)), S((2,5),(2,4),(1,1)),
 S((4,1),(4,3),(3,1)), S((4,2),(4,2),(3,1)),
 ((4,4,'c'),(3,1,'s')), ((5,3,'c'),(4,1,'c')), ((6,3,'c'),(1,1,'s')),
 S((5,2),(4,1),(3,1),(2,1)), S((6,1),(5,1),(4,2)),
 S((5,1),(5,1),(5,1),(4,1)), S((4,1),(4,1),(4,1),(7,1)),
 ((4,3,'c'),(7,1,'s')), ((3,4,'s'),(7,1,'c')),
]
end=time.monotonic()+272
pending=[]
for i,g in enumerate(cases):
    if time.monotonic()>end-1: break
    r=search(g,9,min(14,max(6,(end-time.monotonic())/(len(cases)-i))),end)
    if r=="HIT": break
    if r=="OPEN": pending.append(g)
else:
    for g in pending:
        if time.monotonic()>end-2: break
        if search(g,9,end-time.monotonic(),end)=="HIT": break
```
