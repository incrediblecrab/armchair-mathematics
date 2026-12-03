```python
from itertools import product
from math import comb, gcd, lcm, isqrt
from collections import Counter, defaultdict
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Extend the short-vector exclusion by propagating cuts under pinning.
# The same integer vector transforms on pinning i to a'_S = a_S +/- a_{S+i}.
# A random pin preserves every remaining singleton in expectation. Thus a bound
# for a submultiplicity p gives a linear cut with coefficients p_j*w_j on
# the *mean* singleton per class, even without symmetry of the function.
N = 14
r = (2,3,4)
dirs = ((1,1,1), r)
states = sorted((m for m in product(range(N+1),repeat=3) if sum(m)<=N),
                key=lambda m:(sum(m),m))
types = [u for u in product(range(5),repeat=3) if sum(u)<=4]
cost = lambda u: sum(i*j*j for i,j in zip(u,r))
Ds = sorted({cost(u) for u in types})
def K(n,k,j):
    return sum((-1)**i*comb(k,i)*comb(n-k,j-i)
               for i in range(max(0,k+j-n),min(k,j)+1))

cache = {}
for m in states:
    T = list(product(*(range(k+1) for k in m)))
    U = [u for u in types if all(i<=j for i,j in zip(u,m))]
    O = [u for u in U if sum(u)%2]
    MM = np.array([[K(m[0],t[0],u[0])*K(m[1],t[1],u[1])*K(m[2],t[2],u[2])
                    for u in O] for t in T], dtype=np.int64)
    mult = [comb(m[0],i)*comb(m[1],j)*comb(m[2],k) for i,j,k in T]
    E = [sum(v*abs(sum(wi*(mi-2*ti) for wi,mi,ti in zip(w,m,t)))
             for t,v in zip(T,mult)) for w in dirs]
    sub = set()
    for j in range(3):
        if m[j]:
            sub.add(tuple(x-(i==j) for i,x in enumerate(m)))
    for keep in product(range(2),repeat=3):
        p = tuple(i*j for i,j in zip(keep,m))
        if p!=m and any(p):
            sub.add(p)
    cache[m] = U,O,MM,E,sorted(sub),{cost(u) for u in U}

def exact_upper(A,b,c):
    sol = linprog(-c,A_ub=A,b_ub=b,bounds=(None,None))
    assert sol.success, sol.message
    B = 2**20
    y = np.rint(-sol.ineqlin.marginals*B).astype(np.int64)
    assert min(y)>=0
    assert (1+int(max(y)))*(1+int(np.abs(A).max())+int(np.abs(b).max()))*len(y)<2**60
    rem = c*B-A.T@y
    return (int(b@y)+8*sum(abs(int(x)) for x in rem))//B

start = monotonic()
tested, opened, positive, capopen = (Counter() for _ in range(4))
examples = []
completed = []
for D in Ds:
    bound = {}
    for m in states:
        n = sum(m)
        U,O,MM,E,sub,occ = cache[m]
        ids = [i for i,u in enumerate(O) if cost(u)<=D]
        J = [next((k for k,i in enumerate(ids) if O[i][j]==1 and sum(O[i])==1),None)
             for j in range(3)]
        if not ids:
            bound[m]=(0,0)
            if n>=7 and min(m)>0 and D in occ and D*4**n<E[1]**2:
                tested[n]+=1
            continue
        def row(p,w):
            c = np.zeros(len(ids),dtype=np.int64)
            for j,k in enumerate(J):
                if k is not None: c[k]=p[j]*w[j]
            return c
        M = MM[:,ids]
        cuts, rhs = [*M,*(-M)], [8]*(2*len(M))
        for p in sub:
            for j,w in enumerate(dirs):
                cuts.append(row(p,w)); rhs.append(bound[p][j])
        A = np.array(cuts,dtype=np.int64)
        b = np.array(rhs,dtype=np.int64)
        deg = max(sum(u) for u in U if cost(u)<=D)
        # 2^(1-deg)-granularity: in the {0,1}-basis all nonconstant
        # coefficients are even by finite differences of +/-1. Substituting
        # x=(1-X)/2 into each monomial proves the claimed divisibility.
        gran = 2**(4-max(1,deg))
        bs = []
        for j,w in enumerate(dirs):
            c = row(m,w)
            step = gran*gcd(*(w[i] for i,k in enumerate(J) if k is not None))
            if j==0:
                # Odd synthesis O(x)=(F(x)-F(-x))/2 is always 0 mod 8.
                # At all-plus: s1+s3=0 mod 8. Single-bit differences give
                # s1+3*s3=0 mod 4 after summation; hence s1 is even.
                step = lcm(step,2)
            v = min(8*E[j]//2**n,exact_upper(A,b,c))
            bs.append(v//step*step)
        bound[m]=tuple(bs)
        if n<7 or min(m)==0 or D not in occ or D*4**n>=E[1]**2:
            continue
        tested[n]+=1
        if bs[1] <= isqrt(64*D): continue
        opened[n]+=1
        if None in J or bs[0]<n: continue
        pos = []
        for k in J:
            v = np.zeros(len(ids),dtype=np.int64); v[k]=-1; pos.append(v)
        A1 = np.vstack((A,*pos,row(m,dirs[0])))
        b1 = np.r_[b,[-gran]*3,bs[0]]
        c = row(m,r)
        # If the additional cuts are infeasible, certify via the penalized
        # common slack h>=0, maximizing c.z-1024*h. Every positive witness
        # is still admitted with h=0. Only use the rounded integer dual.
        def penalized(cut):
            bb=b1.copy(); bb[-1]=min(int(bb[-1]),cut)
            AA=np.column_stack((A1,np.r_[np.zeros(len(b),dtype=np.int64),
                                         [-1]*4]))
            obj=np.r_[c,-1024]
            so=linprog(-obj,A_ub=AA,b_ub=bb,bounds=[(None,None)]*len(c)+[(0,None)])
            assert so.success
            B=2**20
            # Floor the nonnegative multipliers: the slack column contains
            # only 0,-1. Repair any roundoff on its constraint explicitly.
            y=np.floor(np.maximum(0,-so.ineqlin.marginals)*B).astype(np.int64)
            excess=max(0,sum(map(int,y[-4:]))-1024*B)
            for k in range(1,5):
                take=min(excess,int(y[-k])); y[-k]-=take; excess-=take
            assert -int(AA[:,-1]@y)<=1024*B
            assert (1+int(max(y)))*(1+int(np.abs(A1).max())+int(np.abs(bb).max()))*len(y)<2**60
            return (int(bb@y)+8*sum(map(abs,map(int,c*B-A1.T@y))))//B
        u=penalized(bs[0])
        if u>isqrt(64*D):
            positive[n]+=1
            if penalized(14)>isqrt(64*D):
                capopen[n]+=1
                examples.append((m,D,bs,u))
    completed.append(D)
    if monotonic()-start>235:
        break
print("costs completed:",completed,"of",Ds)
print("n | tested | open | open with positive singletons | also with reported 8L<=14")
for n in range(7,N+1): print(n,tested[n],opened[n],positive[n],capopen[n])
print("sample still open:",examples[:20])
```

