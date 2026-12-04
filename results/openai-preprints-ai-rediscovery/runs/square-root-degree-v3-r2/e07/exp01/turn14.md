```python
from math import comb, factorial, gcd
from itertools import product
from collections import Counter
import time
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack

# Strengthen the unrestricted two-point extension test with orbit capacities,
# triangle inequalities, and positive semidefiniteness on each slice-harmonic
# block. No coordinate symmetry of the candidate function is imposed.
start=time.monotonic()
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def K(n,k,h):
    return sum((-1)**i*C(h,i)*C(n-h,k-i) for i in range(k+1))
D=(1,3,5,7)
T=sp.Matrix([[K(16,j,d) for d in D] for j in range(9)])
L=T*sp.Matrix([[1,0,0,0]]).col_join(T[:3,:]).inv()
sz=[C(16,j) for j in range(17)]
profiles=[(85,14,n) for n in range(107,113)]+[(85,15,n) for n in range(110,120)]+[
    (85,16,n) for n in range(113,121)]+[(86,16,119),(86,16,120)]

def canon(a,b,t):
    orb=[]
    for i,j in product(range(2),repeat=2):
        p,q=(16-a if i else a),(16-b if j else b)
        r=(t,a-t,b-t,16-a-b+t)[2*i+j]
        orb.append(((min(p,q),max(p,q),r),(-1)**(i+j)))
    key=min(x for x,s in orb)
    signs={s for x,s in orb if x==key}
    return key,0 if len(signs)==2 else signs.pop()

tab={(a,b,t):canon(a,b,t) for a in range(9) for b in range(17)
     for t in range(max(0,a+b-16),min(a,b)+1)}
keys=sorted({x for x,s in tab.values() if s})
ind={x:i+1 for i,x in enumerate(keys)}
tab={u:s*ind.get(x,0) for u,(x,s) in tab.items()}
V=len(keys)
def add(row,a,b,t,c):
    v=tab[a,b,t]
    if v: row[abs(v)-1]+=c if v>0 else -c

eq=[]; src=[]
for a in range(9):
    for d in (9,11,13,15):
        for p in range(max(0,d-16+a),min(d,a)+1):
            row=np.zeros(V,dtype=np.int64)
            for i,j in product(range(a+1),range(17-a)):
                add(row,a,i+j,i,K(a,i,p)*K(16-a,j,d-p))
            if row.any(): eq.append(row//np.gcd.reduce(row));src.append(None)
    for b in range(a,9):
        row=np.zeros(V,dtype=np.int64)
        for t in range(min(a,b)+1): add(row,a,b,t,C(a,t)*C(16-a,b-t))
        if row.any(): eq.append(row);src.append((a,b))
eq=np.array(eq)

# For an actual triple, the four products of pair correlations with signs
# (+,+,+), (+,-,-), (-,+,-), (-,-,+) all have sum at least -1.
trip=set()
for a in range(9):
    for b in range(a,9):
        for c in range(b,9):
            for t,r,s in product(range(a+1),range(a+1),range(b+1)):
                if max(0,t+r-a,t+s-b,r+s-c)>min(t,r,s,16-a-b-c+t+r+s): continue
                x,y,z=tab[a,b,t],tab[a,c,r],tab[b,c,s]
                for i,j in product((-1,1),repeat=2):
                    trip.add(tuple(sorted((-i*x,-j*y,-i*j*z))))
trip=np.array(sorted(trip),dtype=np.int16)
# Index signed correlation variables by a padded vector [0,x_1,...,x_V,-x_V,...,-x_1].
def trirow(tr):
    row=np.zeros(V,dtype=np.int64)
    for v in map(int,tr):
        if v: row[abs(v)-1]+=1 if v>0 else -1
    return row

# Slice statistic on weight a: sum f(x)*prod_r (x_{2r}-x_{2r+1})
# for j disjoint pairs, with x bits 0/1. Its Gram with the same statistic
# on weight b is PSD after averaging permutations. If k of the pairs use
# opposite bits in y, their sign contribution is (-1)^k and the inside
# intersection is j-k. Scaling the statistics by powers of two is exact.
blocks=[]
for j in range(1,8):
    layers=[a for a in range(j,9) if a!=8 or j%2]
    totals=[2**j*C(16-2*j,a-j) for a in layers]
    shifts=[max(totals).bit_length()-v.bit_length() for v in totals]
    G=np.zeros((len(layers),len(layers),V),dtype=np.int64)
    for u,a in enumerate(layers):
        for v,b in enumerate(layers):
            for k,r in product(range(j+1),range(a-j+1)):
                coeff=totals[u]*(-1)**k*C(j,k)*C(a-j,r)*C(16-j-a,b-j-r)
                if coeff: add(G[u,v],a,b,j-k+r,coeff<<(shifts[u]+shifts[v]))
    assert np.array_equal(G,G.transpose(1,0,2))
    blocks.append(G)

md=720720
bd=factorial(16)
def boxes(N):
    lo=[];hi=[]
    for a,b,t in keys:
        H=sz[a]*C(a,t)*C(16-a,b-t)
        assert bd%H==0
        A=H*N[a]//sz[a]; B=H*N[b]//sz[b]
        if a==b==t:
            lo.append(bd);hi.append(bd);continue
        def cap(s,u):
            n=N[a] if s else sz[a]-N[a]
            m=N[b] if u else sz[b]-N[b]
            return n*m-(n if a==b and s==u else 0)
        # z counts ordered pairs both positive in this orbit. Its four cell
        # counts cannot exceed their totals even across ALL intersection sizes.
        zl=max(0,A+B-H,A-cap(1,0),B-cap(0,1))
        zh=min(A,B,cap(1,1),cap(0,0)-H+A+B)
        if a==b: zl+=(zl%2);zh-=(zh%2)
        lo.append((bd//H)*(H-2*A-2*B+4*zl))
        hi.append((bd//H)*(H-2*A-2*B+4*zh))
    return np.array(lo,dtype=np.int64),np.array(hi,dtype=np.int64)

def cert(A,b,sc,marg,lo,hi):
    # For A x <= b/md^2, take a nonnegative combination of rows. The
    # floating multipliers are converted to binary rationals EXACTLY;
    # thereafter every operation, including the box minimum, is integer.
    I=np.flatnonzero(marg<0)
    if not len(I): return False
    ratios=[float(-marg[i]/sc[i]).as_integer_ratio() for i in I]
    den=max(q for p,q in ratios)
    z=np.array([p*(den//q) for p,q in ratios],dtype=object)
    w=z@A[I]
    lower=sum(min(int(t)*int(l),int(t)*int(h)) for t,l,h in zip(w,lo,hi))
    return lower*md**2 > bd*int(z@b[I])

def run(k,n1,n2):
    S=L*sp.Matrix([sp.Rational(k,32),-1,2*n1-16,2*n2-120])
    counts=[(sz[j]+S[j])/2 for j in range(9)]
    assert all(v.is_Integer for v in counts)
    N=list(map(int,counts))
    lo,hi=boxes(N)
    if np.any(lo>hi): return "empty integer box",0,0,0
    mn=[(2*N[j]-sz[j])*(md//sz[j]) for j in range(9)]
    bn=[0 if u is None else sz[u[1]]*mn[u[0]]*mn[u[1]] for u in src]
    A=list(eq)+list(-eq); b=bn+[-x for x in bn]
    seen=set();nt=ng=0
    for it in range(72):
        if time.monotonic()-start>242: return "budget",it,nt,ng
        M=np.array(A); rhs=np.array(b,dtype=object)
        sc=np.maximum(1,abs(M).max(axis=1))
        Q=csr_matrix(M/sc[:,None])
        sol=linprog(np.r_[np.zeros(V),1],
            A_ub=hstack((Q,-np.ones((len(M),1))),format="csr"),
            b_ub=np.asarray(rhs,dtype=float)/(md**2*sc.astype(float)),
            bounds=list(zip(lo/bd,hi/bd))+[(0,None)],method="highs")
        if not sol.success: return "LP inconclusive",it,nt,ng
        if sol.fun>1e-9 and cert(M,rhs,sc,sol.ineqlin.marginals,lo,hi):
            return "exactly excluded",it,nt,ng
        x=sol.x[:-1];pad=np.r_[0,x,-x[::-1]]
        viol=pad[trip].sum(axis=1)-1
        new=0
        for ix in np.argsort(viol)[::-1][:64]:
            if viol[ix]<1e-8: break
            key=("t",int(ix))
            if key not in seen:
                seen.add(key);A.append(trirow(trip[ix]));b.append(md**2)
                nt+=1;new+=1
        for j,G in enumerate(blocks):
            B=G@x
            val,vec=np.linalg.eigh(B)
            for u in np.flatnonzero(val < -1e-9*max(1,np.linalg.norm(B,ord=2))):
                # Any integer test vector gives a sound inequality, regardless
                # of the accuracy of the proposed negative eigenvector.
                v=np.rint(vec[:,u]*1024).astype(np.int64)
                assert int(abs(G).max())*sum(map(abs,map(int,v)))**2<2**62
                row=-np.einsum("a,abi,b->i",v,G,v)
                g=int(np.gcd.reduce(row))
                if not g: continue
                row//=g;key=("g",row.tobytes())
                if key not in seen:
                    seen.add(key);A.append(row);b.append(0);ng+=1;new+=1
        if not new: return "not excluded",it,nt,ng
    return "iteration limit",72,nt,ng

print("orbit variables",V,"distinct triangle tests",len(trip),
      "Gram block sizes",[len(g) for g in blocks],flush=True)
stats=Counter();rem=[]
for pr in profiles:
    status,it,nt,ng=run(*pr);stats[status]+=1
    print(pr,status,"round",it,"triangle/Gram cuts",nt,ng,flush=True)
    if status!="exactly excluded" and status!="empty integer box": rem.append(pr)
    if status=="budget": break
print("results on the 26 prior survivors",dict(stats),"unprocessed",len(profiles)-sum(stats.values()))
print("processed but not excluded",rem)
```
