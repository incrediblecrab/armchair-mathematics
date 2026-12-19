```python
from collections import Counter
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Only the independent doubled core remains. Put an outside singleton at
# 0 and the seven doubled points at e_i. The remaining 15 simple points
# have total (1,...,1). Their k-subset sum distribution lives in just
# 36 coordinate-permutation orbits. Demand a NONNEGATIVE distribution
# on all 36 orbits, not just vanishing at the directly forbidden ones.
# Fourier-transform it simultaneously in every orbit of normal vectors.
start=monotonic()
V=np.indices((3,)*7,dtype=np.int8).reshape(7,-1).T
types=sorted(set((int((v==1).sum()),int((v==2).sum())) for v in V))
H=len(types)
vid=np.array([types.index((int((v==1).sum()),int((v==2).sum()))) for v in V])
rep=np.array([V[np.flatnonzero(vid==j)[0]] for j in range(H)])
freq=np.bincount(vid)
phase=V@rep.T%3
K=np.array([[np.bincount(vid,weights=phase[:,j]==t,minlength=H).astype(int)
             for j in range(H)] for t in range(3)]).transpose(2,1,0)
assert np.all(K.sum(2)==freq[:,None])
conj=[types.index((b,a)) for a,b in types]
complement=[types.index((7-a-b,b)) for a,b in types]
cap6=(16,16,16,16,16,16,15,12)
wlist=[(15-i-j,i,j) for i in range(16) for j in range(16-i)]
def layers(w):
    f=np.zeros((16,3),np.int64); f[0,0]=1
    for t,b in enumerate(w):
        for _ in range(b): f[1:]+=np.roll(f[:-1],t,axis=1)
    return f
F=np.array([layers(w) for w in wlist])
# Further direct restrictions from the zero anchor and the cap:
# 0, +/-e_i, and -e_i-e_j cannot be residual points.
badpoint={(0,0),(1,0),(0,1),(0,2)}
def possible(k,j):
    a,b=types[j]
    L=2*a+b+k
    if L in (2,3,14,15,26,27): return False
    if k==1 and (a,b) in badpoint: return False
    return True

def system(quot=None):
    idx={}; lo=[]; hi=[]
    def var(key,ub):
        i=len(lo); idx[key]=i; lo.append(0); hi.append(int(ub))
        return i
    # M(k,j) also determines M(15-k,complement(j)).
    for k in range(1,8):
        for j in range(H):
            if possible(k,j) and possible(15-k,complement[j]):
                var(("M",k,j),min(comb(15,k),int(freq[j]) if k==1 else comb(15,k)))
    # Oriented characters are aggregated under coordinate permutations
    # only. One representative of a pair of conjugate blocks suffices.
    normals=[j for j in range(1,H) if j<=conj[j]]
    lists={}
    for j in normals:
        a,b=types[j]; p=(7-a-b,a,b)
        ls=[]
        for i,w in enumerate(wlist):
            if (w[1]-w[2]-a+b)%3: continue
            if quot is not None and (a,b) in ((0,7),(7,0)):
                # Quotient counts supplied for lambda=(1,...,1).
                target=quot if a==7 else (quot[0],quot[2],quot[1])
                if w!=target: continue
            if any(w[t]+int(t==0)>cap6[p[t]] for t in range(3)): continue
            ls.append((i,var(("Y",j,i),freq[j])))
        lists[j]=ls
    rr=[]; cc=[]; vals=[]; B=[]
    def row(terms,target):
        r=len(B)
        for col,val in terms:
            if val:
                rr.append(r); cc.append(col); vals.append(int(val))
        B.append(int(target))
    for k in range(1,8):
        row([(i,1) for (typ,kk,j),i in idx.items() if typ=="M" and kk==k],comb(15,k))
    for j in normals:
        ls=lists[j]
        row([(i,1) for w,i in ls],freq[j])
        for k in range(1,8):
            for t in (0,1):
                terms=[(i,F[w,k,t]) for w,i in ls]
                terms.extend((idx["M",k,h],-K[j,h,t]) for h in range(H) if ("M",k,h) in idx)
                row(terms,0)
        if j==conj[j]:
            for w,i in ls:
                v=wlist[w]
                if v[1]>=v[2]: continue
                wi=wlist.index((v[0],v[2],v[1]))
                row([(i,1),(idx["Y",j,wi],-1)],0)
    # Third moments: any three DISTINCT support points are affinely
    # independent. Split by number of core points and use the anchor
    # explicitly; binomial coefficients here are on support, not terms.
    for t in (2,3):
        for nc in range(t):
            for anchor in (0,1):
                nw=t-nc-anchor
                if nw<=0: continue
                terms=[]
                for j in normals:
                    a,b=types[j]; p=(7-a-b,a,b); f=1+int(j!=conj[j])
                    for u,col in lists[j]:
                        w=wlist[u]
                        val=sum(comb(p[v],nc)*comb(w[v],nw) for v in (range(1) if anchor else range(3)))
                        terms.append((col,f*val))
                row(terms,comb(7,nc)*comb(15,nw)*(3**(8-t)-1))
    # No opposite pair of residuals: 0 is in the cap. No difference
    # constraints obtained from a guessed distribution are used.
    if ("M",2,types.index((0,0))) in idx:
        hi[idx["M",2,types.index((0,0))]]=0
    A=coo_matrix((np.array(vals,np.int64),(rr,cc)),shape=(len(B),len(lo))).tocsr()
    A.sum_duplicates()
    return A,np.array(B,np.int64),np.array(hi,np.int64),idx

def check(quot):
    A,b,hi,idx=system(quot)
    sc=np.maximum(1,np.maximum(np.asarray(abs(A).max(axis=1).toarray()).ravel(),abs(b)))
    M=A.multiply(1/sc[:,None]).tocsr()
    z=linprog(np.zeros(len(hi)),A_eq=M,b_eq=b/sc,bounds=list(zip(np.zeros(len(hi)),hi)),
              method="highs",options={"time_limit":6})
    if z.success: return "open",None
    # Find separating multipliers for a bounded box. Introduce slacks
    # ONLY for negative reduced costs; verify the final gap over Z.
    from scipy.sparse import hstack,eye
    mat=hstack((-M.T,-eye(len(hi))),format="csr")
    dual=linprog(np.r_[b/sc,hi],A_ub=mat,b_ub=np.zeros(len(hi)),
        bounds=[(-1,1)]*len(b)+[(0,None)]*len(hi),method="highs",
        options={"time_limit":9})
    if not dual.success: return "solver limit",None
    den=10**11; w=np.rint(dual.x[:len(b)]*(den/sc)).astype(np.int64)
    assert sum(abs(int(t))*int(v) for t,v in zip(w,sc))<2**62
    low=sum(min(0,int(t))*int(h) for t,h in zip(A.T@w,hi))
    gap=int(w@b)-low
    return ("exact exclusion" if gap<0 else "uncertified"),gap

# Check the complete transform with indexed subset DP on an explicit
# set, independently of cap or avoidance, including imaginary phases.
test=V[[2,31,40,59,228,1311,1901,2000]]
pw=3**np.arange(6,-1,-1)
subs=np.array([((test*np.array([(mask>>i)&1 for i in range(8)])[:,None]).sum(0)%3)@pw
               for mask in range(256)])
for k in (1,3,5):
    m=np.bincount(vid[subs[[i for i in range(256) if i.bit_count()==k]]],minlength=H)
    for j in (1,5,10,19,H-1):
        rhs=(m[:,None]*K[j]).sum(0); lhs=np.zeros(3,np.int64)
        for lam in V[vid==j]:
            y=np.bincount(test@lam%3,minlength=3)
            f=np.zeros((9,3),np.int64); f[0,0]=1
            for t,c in enumerate(y):
                for _ in range(c): f[1:]+=np.roll(f[:-1],t,axis=1)
            lhs+=f[k]
        assert np.array_equal(lhs,rhs)

# The remaining singleton totals under sum(coords) add to 7=1 mod 3.
# The seven doubles are in class 1; the fixed singleton is in class 0.
counts=Counter(); survivors=[]; gaps=[]
for w in wlist:
    if (w[1]-w[2]-1)%3 or w[1]>cap6[7]: continue
    ans,gap=check(w)
    counts[ans]+=1
    if ans!="exact exclusion": survivors.append(w)
    else: gaps.append((w,gap))
print("Independent-core Fourier pair-distribution screen, quotient counts on 15 residual singles",
      dict(counts),"elapsed",round(monotonic()-start,1),flush=True)
print("exact gaps (numerator over 10^11)",gaps,flush=True)
print("remaining (outside fiber containing 0, core fiber, opposite outside fiber)",survivors,flush=True)
```
