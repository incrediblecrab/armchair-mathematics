```python
from itertools import product, permutations, combinations_with_replacement
from collections import Counter
from math import factorial, prod
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

# Refine the local Boolean problem at a pair of centers. Every center
# and every one of its T-neighbors force a second center at mixed T,F
# displacement, by the two occupied lines conclusion.
P = list(permutations(range(4)))
I = P.index(tuple(range(4)))
def mul(a,b): return P.index(tuple(P[b][k] for k in P[a]))
inv = [next(b for b in range(24) if mul(a,b)==I) for a in range(24)]
def ct(p):
    u=set(range(4)); z=[]
    while u:
        a=min(u); k=0
        while a in u:
            u.remove(a); a=P[p][a]; k+=1
        z.append(k)
    return [(1,1,1,1),(1,1,2),(2,2),(1,3),(4,)].index(tuple(sorted(z)))
ty=list(map(ct,range(24)))
T=[i for i in range(24) if ty[i]==1]
F=[i for i in range(24) if ty[i]==4]
d=(T[0],F[0],I,I)
def classes(pin):
    K=[g for g in range(24) if mul(g,pin)==mul(pin,g)]
    cs=sorted({tuple(sorted({mul(mul(inv[g],x),g) for g in K})) for x in range(24)})
    return cs,{x:j for j,c in enumerate(cs) for x in c}
C=[]; J=[]
for a in d:
    c,j=classes(a); C.append(c); J.append(j)
def key(x): return x[:2]+tuple(sorted(x[2:]))
sh=sorted({key(x) for x in product(*(range(len(c)) for c in C))})
rep={s:tuple(C[i][v][0] for i,v in enumerate(s)) for s in sh}
def sz(s): return prod(len(C[i][v]) for i,v in enumerate(s))*(1+(s[2]!=s[3]))
def odd(x): return sum(ty[a] in (1,4) for a in x)%2
ev=[s for s in sh if not odd(rep[s])]
od=[s for s in sh if odd(rep[s])]
ei={s:i for i,s in enumerate(ev)}; oi={s:i for i,s in enumerate(od)}
from scipy.sparse import coo_matrix
rows=[]; cols=[]; vals=[]
def shape(p): return key(tuple(J[i][x] for i,x in enumerate(p)))
for j,s in enumerate(ev):
    p=rep[s]
    for k,S in enumerate((T,F)):
        cnt=Counter()
        for i in range(4):
            for t in S:
                v=p[:i]+(mul(t,p[i]),)+p[i+1:]
                cnt[oi[shape(v)]+k*len(od)]+=1
        for r,v in cnt.items(): rows.append(r); cols.append(j); vals.append(v)
M=coo_matrix((vals,(rows,cols)),shape=(2*len(od),len(ev))).tocsc()
b=np.array([sz(s) for s in od]*2)
lo=np.zeros(len(ev),dtype=int); hi=np.array(list(map(sz,ev)))
def conflict(p,q):
    h=[ty[mul(a,inv[b])] for a,b in zip(p,q) if a!=b]
    return len(h)==1 or sorted(h) in ([1,1],[4,4])
pins=[(I,)*4,d]
for j,s in enumerate(ev):
    if any(conflict(rep[s],q) for q in pins): hi[j]=0
for q in pins: lo[ei[shape(q)]]=hi[ei[shape(q)]]=1
print("mixed pair",tuple(P[a] for a in d),"projected shape",M.shape,
      "free",sum(lo!=hi),"nonzeros",M.nnz,flush=True)
r=linprog(np.zeros(len(ev)),A_eq=M,b_eq=b,bounds=list(zip(lo,hi)),method="highs")
print("LP",r.message,flush=True)
if r.success:
    print("forced zeros at LP vertex (not necessarily universal)",sum(abs(r.x)<1e-8),flush=True)
    r=milp(np.zeros(len(ev)),integrality=np.ones(len(ev)),bounds=Bounds(lo,hi),
           constraints=LinearConstraint(M,b,b),options={"time_limit":25})
    print("integer",r.message,flush=True)
    if r.x is not None:
        z=np.rint(r.x).astype(int)
        assert np.array_equal(M@z,b) and np.all(lo<=z) and np.all(z<=hi)
        print("checked orbit counts; total",sum(z),flush=True)

# Exact decomposition on V4^4 subfibers. D_i=T_i-F_i: D_i^2 is
# 16 times the projector off V4-invariant functions. Verify this from
# the one-block multiplication table, then verify the polynomial killing
# each odd number of active D_i's is invertible there.
V=[a for a in range(24) if ty[a] in (0,2)]
D=np.zeros((24,24),dtype=int); K=D.copy()
for x in range(24):
    for t in T: D[mul(t,x),x]+=1
    for t in F: D[mul(t,x),x]-=1
    for v in V: K[mul(v,x),x]+=1
assert np.array_equal(D@D,16*np.eye(24,dtype=int)-4*K)
print("D^2=16I-4[V4]; possible sum(D_i) on weight 1 or 3:",
      [sorted({sum(z) for z in product((-4,4),repeat=k)}) for k in (1,3)],flush=True)
# Thus each of the 648 even V4^4 fibers has only weights 0,2,4.
# The Hamming distance distribution around a *center* satisfies
# x0=1,x1=0, average distance 3, and sum (-1)^d x_d=16.
# Around every triple of symbols, the 0/1 completion count equals
# (n_ab+n_ac+n_bc)/4-m/32. In particular 8 divides m.
for m in range(8,65,8):
    a3=(m-16)//2; a2=m//4+2; a4=a2+3
    if a3>=0: print("fiber weight, pinned distance enumerator:",m,(1,0,a2,a3,a4))
```
