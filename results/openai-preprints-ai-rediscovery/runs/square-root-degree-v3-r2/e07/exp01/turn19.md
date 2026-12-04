```python
from math import comb, factorial, gcd
from itertools import product, combinations_with_replacement
from functools import reduce
from collections import Counter
import time
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Diagonalize both arguments of the two-point parity extension. There are
# just 40 unknowns: p[d,e,u] = sum v_S v_T over ordered pairs of supports
# of sizes d,e with intersection u, where v_S = 64*fhat(S) is integral.
# Add integer second-moment cuts on the Walsh coefficients themselves.
start = time.monotonic()
D = (1,3,5,7)
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
def fall(n,k):
    return C(n,k)*factorial(k)
def K(n,j,d):
    return sum((-1)**i*C(d,i)*C(n-d,j-i) for i in range(j+1))
pairs = [(d,e,u) for d in D for e in D if d<=e for u in range(d+1)]
nv = len(pairs)
ds,es,us = np.array(pairs).T
sz = [C(16,j) for j in range(17)]
T = sp.Matrix([[K(16,j,d) for d in D] for j in range(9)])
R = sp.Matrix([[1,0,0,0]]).col_join(T[:3,:]).inv()
orb = [(a,b,t) for a in range(9) for b in range(a,9) for t in range(a+1)]
H = np.array([sz[a]*C(a,t)*C(16-a,b-t) for a,b,t in orb])
aa,bb,tt = np.array(orb).T
oi = {v:i for i,v in enumerate(orb)}

def charsum(d,e,u):
    # Coefficient in prod_i (1 + s_i X + t_i Y + s_i*t_i X Y Z);
    # indices are (|x|,|y|,|x intersect y|).
    z=np.zeros((17,17,17),dtype=np.int64)
    z[0,0,0]=1
    for s,t,n in [(1,1,16-d-e+u),(-1,1,d-u),(1,-1,e-u),(-1,-1,u)]:
        for _ in range(n):
            w=z.copy()
            z[1:]+=s*w[:-1]
            z[:,1:]+=t*w[:,:-1]
            z[1:,1:,1:]+=s*t*w[:-1,:-1,:-1]
    return z[aa,bb,tt]
Q = np.column_stack([charsum(d,e,u)+(charsum(e,d,u) if d!=e else 0) for d,e,u in pairs])
# H_i * C_i = Q_i @ p / 4096, C_i the correlation on spatial orbit i.

# Genuine harmonic Gram blocks in the SUPPORTED Fourier space (no forced
# null eigenvectors). The j-fold contrast multiplies 1_{a in S}-1_{b in S}
# on j ordered disjoint coordinate pairs (a,b). Both contrasts must split
# each pair; aligned splits contribute +1, opposite splits -1.
grams=[]
for j in range(1,8):
    levels=[d for d in D if d>=j]
    G=np.zeros((len(levels),len(levels),nv),dtype=np.int64)
    for h,(d,e,u) in enumerate(pairs):
        if d<j: continue
        v=sum((-1)**(j-r)*C(j,r)*fall(u,r)*fall(16-d-e+u,r)*
              fall(d-u,j-r)*fall(e-u,j-r) for r in range(j+1))
        a,b=levels.index(d),levels.index(e)
        G[a,b,h]=G[b,a,h]=v
    G//=int(np.gcd.reduce(G.ravel()))
    grams.append(G)

# For each marked j-set U, W_d=sum_{S contains U, |S|=d} v_S.
# Besides W_d, each sum_d binom(d-j,k)W_d / 2^(7-j-k) is integral:
# sum the (j+k)-fold corner differences of (1-f)/2 over supersets of U.
# For any integer combination z=c.W/h, E[(z-m)(z-m-1)] >= 0.
def integer_directions(j):
    deg=[d for d in D if d>=j]
    h=2**(7-j)
    gen=[tuple(h*int(a==b) for b in deg) for a in deg]
    gen.extend(tuple(2**k*C(d-j,k) for d in deg) for k in range(8-j))
    gen=list(set(gen)-{(0,)*len(deg)})
    out=set()
    def save(v):
        if not any(v): return
        if next(t for t in v if t)<0: v=tuple(-t for t in v)
        g=reduce(gcd,v,h)
        out.add((tuple(t//g for t in v),h//g))
    for k in (1,2,3):
        for terms in combinations_with_replacement(gen,k):
            for signs in product((-1,1),repeat=k-1):
                save(tuple(sum(t[i]*s for t,s in zip(terms,(1,)+signs)) for i in range(len(deg))))
    return deg,sorted(out)
dirs=[integer_directions(j) for j in range(1,8)]
print("Fourier pair unknowns",nv,"PSD block sizes",[len(g) for g in grams],
      "integer moment directions",[len(x) for _,x in dirs],flush=True)

# Generate all actual spatial triangle tests, separated numerically but
# only added as exact integer inequalities when needed.
tri=[]
for a in range(9):
    for b in range(a,9):
        for c in range(b,9):
            for t,r,s in product(range(a+1),range(a+1),range(b+1)):
                if max(0,t+r-a,t+s-b,r+s-c)>min(t,r,s,16-a-b-c+t+r+s): continue
                tri.append((oi[a,b,t],oi[a,c,r],oi[b,c,s]))
tri=np.array(tri)
signs=np.array(list((i,j,i*j) for i,j in product((-1,1),repeat=2)))
def normalized(row,b):
    v=np.asarray(row,dtype=np.int64)
    g=gcd(int(np.gcd.reduce(v)),int(b))
    return v//max(1,g),int(b)//max(1,g)
def run(pr):
    k,n1,n2=pr
    A=R*sp.Matrix([sp.Rational(k,32),-1,2*n1-16,2*n2-120])
    V={d:int(64*a) for d,a in zip(D,A)}
    N=np.array([int((sz[j]+a)/2) for j,a in enumerate(T*A)])
    rows=[]; rhs=[]
    def add(row,b):
        rr,bb=normalized(row,b)
        rows.append(rr);rhs.append(bb)
    def eq(row,b):
        add(row,b);add(-row,-b)
    for d,e in combinations_with_replacement(D,2):
        eq(((ds==d)&(es==e)).astype(np.int64),V[d]*V[e])
    for h in range(0,15,2):
        eq((1+(ds!=es).astype(np.int64))*(ds+es-2*us==h),4096*int(h==0))
    for i,(a,b,t) in enumerate(orb):
        if a==b==t:
            eq(Q[i],4096*int(H[i]))
            continue
        h=int(H[i]);n,m=int(N[a]),int(N[b])
        na,mb=sz[a]-n,sz[b]-m
        p=h*n//sz[a]; q=h*m//sz[b]
        zl=max(0,p+q-h,p-n*mb,q-na*m)
        zh=min(p,q,n*m-(n if a==b else 0),na*mb-(na if a==b else 0)-h+p+q)
        if a==b: zl+=zl%2;zh-=zh%2
        add(-Q[i],-4096*(h-2*p-2*q+4*zl))
        add(Q[i],4096*(h-2*p-2*q+4*zh))

    # Integer test directions in covariance space are profile-dependent only
    # through their mean. Store all directions; add just the violated ones.
    ii=[];ib=[]
    for j,(deg,ls) in enumerate(dirs,1):
        for cs,h in ls:
            c=dict(zip(deg,cs))
            mean_num=sum(c[d]*C(d,j)*V[d] for d in deg)
            m=mean_num//(h*sz[j])
            row=np.array([-(1+int(d!=e))*C(u,j)*c.get(d,0)*c.get(e,0)
                          for d,e,u in pairs],dtype=np.int64)
            b=h*h*sz[j]*m*(m+1)-h*(2*m+1)*mean_num
            z,b=normalized(row,b)
            ii.append(z);ib.append(b)
    ii=np.array(ii);ib=np.array(ib)
    isc=np.maximum(1,abs(ii).max(axis=1))
    seen=set();ns=Counter()
    for it in range(100):
        if time.monotonic()-start>242: return "budget",it,dict(ns)
        M=np.array(rows)
        b=np.array(rhs,dtype=np.int64)
        sc=np.maximum(1,abs(M).max(axis=1))
        # Variables are x=p/4096. Parseval and integrality imply
        # sum_S |v_S| <= sum_S v_S^2 = 4096, hence |p|<=4096^2.
        sol=linprog(np.r_[np.zeros(nv),1],
                    A_ub=np.column_stack((M/sc[:,None],-np.ones(len(b)))),
                    b_ub=b/(4096.*sc),bounds=[(-4096,4096)]*nv+[(0,None)],method="highs")
        if not sol.success: return "LP inconclusive",it,dict(ns)
        if sol.fun>1e-10:
            y=np.maximum(0,-sol.ineqlin.marginals)/sc
            I=np.flatnonzero(y)
            ratios=[float(y[i]).as_integer_ratio() for i in I]
            if ratios:
                den=max(q for _,q in ratios)
                z=np.array([p*(den//q) for p,q in ratios],dtype=object)
                coeff=z@M[I]
                if -4096**2*sum(abs(int(t)) for t in coeff)>int(z@b[I]):
                    return "exactly excluded",it,dict(ns)
        x=sol.x[:-1];nnew=0
        v=(np.einsum("ij,j->i",ii,x)-ib/4096.)/isc
        for ix in np.argsort(v)[::-1][:24]:
            if v[ix]<=1e-9: break
            key=("i",int(ix))
            if key not in seen:
                seen.add(key);add(ii[ix],ib[ix]);nnew+=1;ns["integer"]+=1
        corr=(Q@x)/H
        tv=-(corr[tri]@signs.T)-1
        for flat in np.argsort(tv.ravel())[::-1][:24]:
            if tv.ravel()[flat]<=1e-8: break
            a,s=divmod(int(flat),4)
            key=("t",a,s)
            if key in seen: continue
            seen.add(key)
            ids=tri[a]
            den=int(sp.ilcm(*(int(H[i]) for i in ids)))
            row=sum(-int(t)*(den//int(H[i]))*Q[i].astype(object) for t,i in zip(signs[s],ids))
            g=reduce(gcd,map(int,row),4096*den)
            row=[int(v)//g for v in row];bnd=4096*den//g
            if max([abs(v) for v in row]+[abs(bnd)])>=2**62: continue
            add(row,bnd);nnew+=1;ns["triangle"]+=1
        for j,G in enumerate(grams):
            B=G@x
            val,vec=np.linalg.eigh(B)
            for u in np.flatnonzero(val < -1e-9*max(1,float(max(abs(val))))):
                # Correct even if the eigenvector estimate is inaccurate.
                z=np.rint(2048*vec[:,u]).astype(np.int64)
                if int(abs(G).max())*sum(abs(int(v)) for v in z)**2>=2**62: continue
                row=-np.einsum("i,ijk,j->k",z,G,z)
                key=("g",j,tuple(z))
                if key not in seen:
                    seen.add(key);add(row,0);nnew+=1;ns["Gram"]+=1
        if not nnew: return "not excluded",it,dict(ns)
    return "round cap",100,dict(ns)

profiles=[(85,14,105)]+[(85,15,n) for n in range(114,120)]+[(85,16,n) for n in range(116,121)]
for pr in profiles:
    result=run(pr)
    print(pr,result,"elapsed",round(time.monotonic()-start,1),flush=True)
    if result[0]=="budget": break
```
