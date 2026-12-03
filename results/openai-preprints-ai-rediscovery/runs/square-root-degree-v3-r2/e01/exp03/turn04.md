```python
from math import comb
from itertools import product
from collections import defaultdict, Counter
import numpy as np
from scipy.optimize import linprog
import sympy as S

# A[j] is 16 times the sum of the level-j Fourier coefficients of the
# 0/1 indicator. All individual scaled coefficients are integers: expand
# its integer multilinear polynomial in (1-sign)/2, using degree <= 4.
N=32
cap=[comb(N,j) for j in range(N+1)]
U={}
def register(c):
    H=tuple((-1)**j*sum(c[k]*comb(k,j)*2**(4-k) for k in range(j,5))
            for j in range(5))
    U[H]=tuple(c)
for u,v in product(range(2),repeat=2):
    for s,t in product(range(17),repeat=2): # Markov after rescaling gives <= 16
        a,b=(1-2*u)*s,(2*v-1)*t
        g,l=3*(v-u)-2*a-b,b+a-2*(v-u)
        for m in range(1,16):
            A=m-(16*u+8*a+4*g+2*l)
            c=(u,a,g+A,l-2*A,A)
            if all(0<=sum(c[k]*comb(N-k,j-k) for k in range(min(j,4)+1))<=cap[j]
                   for j in range(N+1)):
                register(c)
register((0,0,0,0,0)); register((1,0,0,0,0))
keys=list(U); index={h:i for i,h in enumerate(keys)}
M=len(keys)
# If cofactor profiles are A,B, let q[r]=(A[r]-B[r])/2.
# q[r] sums scaled coefficients of (r+1)-sets containing the split bit.
# Therefore sum_i q_i[r]=(r+1)*H[r+1], for the n possible splits.
groups=defaultdict(list)
for i,h in enumerate(keys):
    groups[h[4],tuple(x%2 for x in h[:4])].append(i)
edges=[[] for h in keys]
for ids in groups.values():
    for i,j in product(ids,repeat=2):
        a,b=keys[i],keys[j]
        q=tuple((a[k]-b[k])//2 for k in range(4))
        h=tuple(b[k]+(q[k] if k<4 else 0)+(q[k-1] if k else 0) for k in range(5))
        if h in index and i!=j:
            edges[index[h]].append((i,j,*q))
edges=[np.array(e,dtype=np.int64).reshape(-1,6) for e in edges]
print("quartic universe, possible nontrivial splits:",M,sum(map(len,edges)),flush=True)

def minsq(z,k): # Minimum squared norm of k integers summing to z
    if not k: return np.where(z==0,0,100000)
    a,b=np.divmod(abs(z),k)
    return k*a*a+b*(2*a+1)

arity=np.full(M,99)
for v in [0,16]: arity[index[v,0,0,0,0]]=0
dirs=np.array([q for q in product([-1,0,1],repeat=4) if any(q)],dtype=np.int64)
# This is a relaxation, not a reconstruction. Exclude only by exact integer
# inequalities, including when a floating LP suggests a separating vector.
lp_excl=0
for n in range(1,33):
    prev=arity<n
    for i in np.flatnonzero(~prev):
        h=keys[i]; E=h[0]*(16-h[0]); tar=np.arange(1,5)*h[1:]
        es=edges[i]; es=es[prev[es[:,0]]&prev[es[:,1]]]; q=es[:,2:]
        if not len(q): continue
        if np.any((q@dirs.T).max(axis=0)*n < tar@dirs.T): continue
        ss=np.stack([minsq(q[:,r],comb(n-1,r) if r<n else 0) for r in range(4)],axis=1)
        # Each coordinate is relevant at first admission: otherwise its
        # deletion would already have admitted the same profile at n-1.
        # Its incidence energy I=sum_{S contains i}(16*fhat(S))^2 equals
        # 64*Inf_i, hence >=8 (nonzero derivative has support >=1/8),
        # and >=8*|q[0]| by the mean of the signed derivative.
        extra=np.maximum(0,8*np.maximum(1,abs(q[:,0]))-ss.sum(axis=1))
        cost=ss@np.array([12,6,4,3])+3*extra
        if n*min(cost)>12*E: continue
        # Need a convex combination with mean q=tar/n, cost<=12E/n.
        # An integer vector separating the origin proves infeasibility.
        D=np.column_stack((n*q-tar,n*cost-12*E))
        res=linprog([0]*5, A_ub=-D,b_ub=-np.ones(len(D)),
                    bounds=[(None,None)]*4+[(0,None)],method='highs')
        if res.success:
            cert=np.rint(res.x*100000).astype(np.int64)
            if max(map(abs,map(int,cert)))<10**11 and cert[4]>=0 and (D@cert).min()>0:
                lp_excl+=1
                continue
        arity[i]=n
    print(n,int((arity==n).sum()),end="; ",flush=True)
print("\ncertified LP exclusions:",lp_excl)

x=S.symbols("x"); X=S.Poly(x,x,domain=S.QQ)
def var(seq,z):
    a=[S.sign(t) for f in seq if (t:=f.eval(z))!=0]
    return sum(i!=j for i,j in zip(a,a[1:]))
def idx(a,b):
    seq=[a]; b=b.rem(a)
    while not b.is_zero:
        seq.append(b); a,b=b,-a.rem(b)
    return var(seq,0)-var(seq,1)
def win(c):
    f=S.Poly.from_list(c[::-1],x,domain=S.QQ)
    e=f-X
    if e.is_zero:return False
    a=e.sqf_part()
    for z in [0,1]:
        if not a.eval(z): a=a.exquo(X-z)
    q=f.diff()**2-4
    a=a.exquo(a.gcd(q))
    return a.degree()>0 and idx(a,a.diff())+idx(a,a.diff()*q)>0
winners=[(int(arity[i]),U[h]) for i,h in enumerate(keys) if arity[i]<=32 and win(U[h])]
print("surviving winning quartic diagonals by first admitted arity:",sorted(Counter(n for n,c in winners).items()))
print("first examples:",sorted(winners)[:16])
```
