```python
from itertools import product
from math import comb, isqrt
from collections import Counter
from functools import lru_cache
import numpy as np

# Solve the entire degree <=4 branch of the proposed quintic pruning
# problem first. No LP: all global odd parts in this branch are cubics.
# Write (A,B,C,X) for their four cubic level sums in sixteenths:
# ordinary^3, a*ordinary^2, b*ordinary^2, ab*ordinary.
# Evaluating at the all-plus ordinary corner for all four a,b determines
# ALL FOUR unknowns once P,Q,R are fixed. The odd part of ANY Boolean
# function has values in {-1,0,1}, including for unbalanced functions.
signs=np.array(list(product((1,-1),repeat=2)),dtype=np.int64)
z,w=signs.T
W=np.column_stack([np.ones(4,dtype=np.int64),z,w,z*w])
corners=4*np.array(list(product((-1,0,1),repeat=4)),dtype=np.int64)@W
dirs=np.array([(d,H,K) for d,L in [(1,10),(2,12),(4,16)]
               for H in range(L+1) for K in range(L+1)],dtype=np.int64)
d,H,K=dirs.T
def cap(J):
    return np.array([isqrt(256*int(v)) for v in np.maximum.reduce(
        [j*d*d+(H*H if e&1 else 0)+(K*K if e&2 else 0)
         for e,j in enumerate(J) if j>=0])],dtype=np.int64)
def rk(m,l,t):
    return sum((-1)**i*comb(l,i)*comb(m-l,t-i)
               for i in range(max(0,t-m+l),min(l,t)+1))
@lru_cache(None)
def layer(m):
    # Each entry of L @ [R,P,Q,A,B,C,X] is 16 times a layer SUM
    # (not average) of an integer-valued odd part.
    L=[]; bd=[]
    for a,b in signs:
        for t in range(m+1):
            u,v,s,t3=[rk(m,l,t) for l in range(4)]
            L.append([v,a*u,b*u,t3,a*s,b*s,a*b*v])
            bd.append(16*comb(m,t))
    return np.array(L),np.array(bd)
@lru_cache(None)
def cap1(O,E,V):
    V=abs(V)
    if O<=E or O*V*V>=256*(O-E):
        return isqrt(E*(256-V*V))
    for u in range(isqrt(256*O),-1,-1):
        s=256*O-u*u-V*V*(O-E)
        if s>=0 and s*s>=4*u*u*V*V*(O-E): return u
    raise AssertionError
N=20; S=2**20
mult=np.array([(a,b,c,N-a-b-c) for a in range(N+1) for b in range(N+1-a)
               for c in range(N+1-a-b) if min(a,b,c,N-a-b-c)==0])
def dual(J):
    rows=[(int(bool(e&1)),int(bool(e&2)),j) for e,j in enumerate(J) if j>=0]
    V=mult@np.array(rows+[rows[-1]]*(4-len(rows)))
    V=np.unique(V[np.all(V>0,axis=1)],axis=0)
    return (N*S+V-1)//V

def test():
    stages=[Counter() for _ in range(5)]
    rest=[]
    for J in product(range(1,5),range(4),range(4),range(-1,3)):
        j0,j1,j2,jx=J
        if j1<j2: continue
        deg=max(e.bit_count()+j for e,j in enumerate(J) if j>=0)
        def gran(e): return 2**max(0,4-J[e]-int(J[e]==min(J)))
        def cg(mask):
            return 2**(5-max(e.bit_count()+j for e,j in enumerate(J) if j>=0 and mask(e,j)))
        gr=max(gran(0),cg(lambda e,j:j>0))
        gp=max(gran(1),cg(lambda e,j:e&1))
        gq=max(gran(2),cg(lambda e,j:e&2))
        cubic=[j0>=3,j1>=2,j2>=2,jx>=1]
        gs=[max(2**(5-deg),gran(e)) if yes else 0 for e,yes in enumerate(cubic)]
        ex=dual(J)
        caps=cap(J)
        # Profile upper bounds after folding one ordinary into exception a,b.
        ca=cap((max(j0,j1-1),max(j1,j0-1),max(j2,jx-1),max(jx,j2-1)))
        cb=cap((max(j0,j2-1),max(j1,jx-1),max(j2,j0-1),max(jx,j1-1)))
        O,E=max(j0,jx),max(j1,j2)
        for P in range(gp,16,gp):
            for Q in range(gq,17-P,gq):
                if (j1==j2 and P<Q) or (P-Q)%2**max(0,4-j1): continue
                zmax=((256*S-P*P*ex[:,0]-Q*Q*ex[:,1])//ex[:,2]).max()
                loR=isqrt(max(0,int(zmax)))+1
                cp=cap1(O,E,P+Q); cm=cap1(O,E,P-Q)
                for R in range(6*gr,35-P-Q,gr):
                    if R<loR or (deg<=3 and R+P+Q>24): continue
                    # Each fixed exceptional cofactor has ordinary degree
                    # <= max(J). Averaging |mean|+sum |singletons| bounds
                    # R+max(P,Q): E|cofactor mean| >= either singleton.
                    # At degree 3 the odd lift gives the mean-inclusive bound.
                    if max(J)<=3 and R+max(P,Q)>24: continue
                    V=corners-np.array([R,P,Q,0])
                    ok=np.ones(len(V),dtype=bool)
                    for e,g in enumerate(gs):
                        ok &= (V[:,e]%g==0) if g else (V[:,e]==0)
                    ok &= (np.abs(R+V[:,3])<=cp)&(np.abs(R-V[:,3])<=cm)
                    base=d*R+H*P+K*Q
                    for m in range(6,R//gr+1):
                        u,v=divmod(R//gr,m)
                        if P*P+Q*Q+gr*gr*((m-v)*u*u+v*(u+1)**2)>256: continue
                        if np.any(base-d*(gr*u)>caps): continue
                        stages[0][J]+=1
                        if not np.any(ok): continue
                        stages[1][J]+=1
                        A=V[ok]
                        L,bd=layer(m)
                        nums=np.column_stack([np.tile([R,P,Q],(len(A),1)),A])@L.T
                        A=A[np.all((nums%16==0)&(np.abs(nums)<=bd),axis=1)]
                        if not len(A): continue
                        stages[2][J]+=1
                        n=m*(m-1)//2
                        mins=gr*(n*u+v*(v-1)//2)
                        G=np.gcd.reduce([d*gs[0],H*gs[1],K*gs[2]])
                        # G=0 means the correction is identically zero;
                        # using modulus 1 in that case merely weakens the cut.
                        G=np.maximum(G,1)
                        Gn=np.gcd(G,2*d*gr)
                        T=A[:,:3]@np.array([3*d,H,K])
                        slack=caps-base
                        A=A[np.all((T<=n*(slack//G*G))&
                                   (-T<=n*(slack//Gn*Gn)+2*d*mins),axis=1)]
                        if not len(A): continue
                        stages[3][J]+=1
                        for idx,h,k,cc in [(1,H,K,ca),(2,K,H,cb)]:
                            for s in (-1,1):
                                # In i = s*a, merged singleton = P+s*b_i,
                                # other exception = Q+s*X_i, ordinary sum
                                # = R-b_i+s*T_ai. Sum over all i:
                                # sum X_i=X and sum T_ai=2*row_a.
                                G=np.maximum(1,np.gcd.reduce(
                                    [abs(s*h-d)*gr,d*gs[idx],k*gs[3]]))
                                diff=(s*h-d)*R+s*(2*A[:,idx,None]*d+A[:,3,None]*k)
                                A=A[np.all(diff<=m*((cc-base)//G*G),axis=1)]
                        if not len(A): continue
                        stages[4][J]+=1
                        rest.append((J,P,Q,R,m,A.tolist()))
    print("stages (profiles, tuples):",[(len(x),sum(x.values())) for x in stages])
    print("surviving corner assignments:",sum(len(t[-1]) for t in rest))
    print("by arity:",sorted(Counter(t[4]+2 for t in rest).items()))
    print("all surviving profiles:",sorted(stages[-1].items()))
    print("first survivors:",rest[:12])
test()
```
