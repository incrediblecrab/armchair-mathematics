```python
from math import comb, lcm
from fractions import Fraction
from functools import cache
from collections import Counter
import base64, zlib, time
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix

start=time.monotonic()
def C(n,i): return comb(n,i) if 0<=i<=n else 0
@cache
def L(n,r): return sum(C(n,i) for i in range(r+1))
def product(p,q,s):
    if min(p,q)==0: return 2*L(max(p,q)+2*s,s)
    return max(2*L(p+2*r,r)*L(q+2*s-2*r,s-r) for r in range(s+1))
layers=[(a,b) for a in range(6) for b in range(6-a)]
H=np.array([8192,3172,1588,598,158,26,3172,968,370,112,22,
            1588,370,98,18,598,112,18,158,22,26],dtype=np.int64)
def weight(p,q):
    return tuple(C(p,a)*C(q,b) for a,b in layers)
def truncated(p,q):
    return max(2*(L(p+2*r,r)*L(q+12-2*r,6-r)-C(p,r)*C(q,6-r))
               for r in range(7))

# Direct, overflow-safe evaluation of all 14 boundary certificates.
# Each Hoffman density times the level size is exactly an integer:
# i/u gives C(u-1,i-1)C(v,k), and k/v gives C(u,i)C(v-1,k-1).
# This test even includes infeasible sextics and cliques with two sextics.
ab=np.array([(p,q) for p in range(2,487) for q in range(p,487)],dtype=np.int64)
p,q=ab.T
cs=np.array([[C(n,j) for j in range(8)] for n in range(501)],dtype=np.int64)
ls=np.array([[L(n,j) for j in range(8)] for n in range(501)],dtype=np.int64)
products=np.stack([2*ls[p+2*r,r]*ls[q+12-2*r,6-r] for r in range(7)],axis=1)
B=products.max(axis=1)
badtop=[]
for side in range(2):
    x,y=(p,q) if side==0 else (q,p)
    for r in range(7):
        t=6-r; u=x+2*r; v=y+2*t+1
        score=ls[u,r]*ls[v,t]
        for i in range(r+1):
            b1=cs[u,i]*cs[v-1,t]
            b2=cs[u-1,i-1]*cs[v,t+1] if i else 0
            score+=np.maximum(b1,b2)
        badtop.append(int(np.count_nonzero(score>B)))
print("single/possibly multiple sextics: direct boundary misses per orientation/radius:",
      badtop,flush=True)

W=np.stack([cs[p,a]*cs[q,b] for a,b in layers],axis=1)
direct=W@H
# A separate rectangle certificate just for the zero-sextic graph.
# The same deterministic split and clipping convention as turn 1.
tree=bytearray(); leaves=Counter(); uncovered=[]
def rect(x,X,y,Y):
    X,y=min(X,Y),max(x,y)
    if x>X or y>Y:
        tree.extend(b'-'); return
    if sum(c*int(h) for c,h in zip(weight(X,Y),H))<=product(x,y,6):
        tree.extend(b'C'); leaves['rect']+=1
        leaves['points']+=sum(Y-max(i,y)+1 for i in range(x,X+1))
    elif x==X and y==Y:
        tree.extend(b'U'); uncovered.append((x,y))
    elif X-x>=Y-y:
        tree.extend(b'P'); m=(x+X)//2
        rect(x,m,y,Y); rect(m+1,X,y,Y)
    else:
        tree.extend(b'Q'); m=(y+Y)//2
        rect(x,X,y,m); rect(x,X,m+1,Y)
rect(2,486,2,486)
ix=np.flatnonzero(direct>B)
ab,W,B,products=ab[ix],W[ix],B[ix],products[ix]
assert sorted(uncovered)==list(map(tuple,ab.tolist())) and len(ab)==3090
print("zero rectangles:",dict(leaves),"uncovered:",len(ab))
print("zero rectangle certificate preorder zlib/base85:",
      base64.b85encode(zlib.compress(tree,9)).decode(),flush=True)

seeds=sorted({
    (2,2),(2,4),(3,7),(6,8),(3,4),(4,5),(12,16),(15,20),
    (7,39),(9,12),(4,21),(13,32),(4,10),(7,17),(3,16),(2,9),
    (5,11),(5,6),(2,5),(7,9),(5,7),(2,10),(4,9),(2,3),(4,6),
    (5,10),(5,12),(4,4),(3,3),(3,5),(3,6),(3,8),(2,7),(2,8),(2,6)
})
rows=[]; rhs=[]; tags=[]; unique=set()
def add(tag,row,bound):
    row=tuple(row)
    if (row,bound) in unique or sum(int(c)*int(h) for c,h in zip(row,H))<=bound: return
    unique.add((row,bound)); rows.append(row); rhs.append(bound); tags.append(tag)
for x,y in seeds:
    for m,n in sorted({(x,y),(y,x)}):
        add((0,m,n),weight(m,n),truncated(m,n))
for y in (1,2,3,4,5,6,8,10,14,20,30,50):
    for m,n in sorted({(1,y),(y,1)}):
        add((1,m,n),weight(m,n),2*L(max(m,n)+12,6))

# A compact dual TEMPLATE is two lists: supporting inequality IDs R
# and pivot layer IDs I. At EVERY pair let
# y = positive_part((rows[R,I]^T)^(-1) W[I]).
# These are always legal multipliers, irrespective of how pivots were
# discovered. Bound the positive coefficient residual with layer caps H.
# Thus a short template list is a real replayable exact certificate:
# no floats, solver, dual-table file, or seed-specific multipliers are
# needed for replay. Include explicit row descriptions in the output.
WO=W.astype(object); HO=H.astype(object); BO=B.astype(object)
cert=[]; singles=[]; minupper=np.array([int(x) for x in W@H],dtype=object)
live=np.ones(len(W),dtype=bool)
priority=sorted(range(len(ab)),key=lambda i:(
    Fraction(int(B[i])-int(sorted(products[i])[-2]),int(B[i])),
    int(ab[i,0]),int(ab[i,1])))

def discover(i,rr,Rf,bf):
    wr=W[i]; b=int(B[i])
    active=np.flatnonzero(-rr.ineqlin.marginals>1e-12)
    if not len(active): return None
    lam=(-rr.ineqlin.marginals[active])*b/bf[active]
    lhs=lam@Rf[active]
    order=np.argsort(np.abs(lhs-wr)/(1+np.abs(lhs)+wr),kind="stable")
    piv=[]; basis={}
    for j in order:
        col=[Fraction(int(rows[t][j])) for t in active]
        for k,v in sorted(basis.items()):
            if col[k]:
                g=col[k]; col=[x-g*y for x,y in zip(col,v)]
        k=next((k for k,c in enumerate(col) if c),None)
        if k is None: continue
        v=col[k]; basis[k]=[x/v for x in col]; piv.append(int(j))
        if len(piv)==len(active): break
    if len(piv)<len(active): return None
    return tuple(map(int,active)),tuple(piv)

def apply_template(template):
    idx,I=template
    # Row-vector convention: lam @ R[:,I] = W[I].
    mat=Matrix([[int(rows[t][j]) for j in I] for t in idx]).inv()
    den=lcm(*(int(x.q) for x in mat))
    num=np.array([[int(den*mat[i,j]) for j in range(mat.cols)] for i in range(mat.rows)],
                 dtype=object)
    todo=np.flatnonzero(live)
    lam=np.maximum(0,WO[todo][:,I]@num)
    sub=np.array([rows[t] for t in idx],dtype=object)
    fee=lam@np.array([rhs[t] for t in idx],dtype=object)
    deficit=np.maximum(0,den*WO[todo]-lam@sub)
    upper=(fee+deficit@HO)//den
    minupper[todo]=np.minimum(minupper[todo],upper)
    passed=todo[upper<=BO[todo]]
    live[passed]=False
    return len(passed)

def run_stage(label):
    Rf=np.array(rows,dtype=float); bf=np.array(rhs,dtype=float)
    mat=Rf*H[None,:]/bf[:,None]; calls=0; discovered=set(); before=live.sum()
    for i in priority:
        if not live[i]: continue
        rr=linprog(-W[i].astype(float)*H/int(B[i]),A_ub=mat,
                   b_ub=np.ones(len(rows)),bounds=(0,1),method="highs")
        assert rr.success,rr.message
        calls+=1
        t=discover(i,rr,Rf,bf)
        if t and t not in discovered:
            discovered.add(t)
            count=apply_template(t)
            if count: cert.append(t)
        if not live[i]: continue
        # Fallback if extreme point degeneracy selects a non-tight pivot.
        den=1<<40
        y=[(int(j),round(float(-rr.ineqlin.marginals[j])*int(B[i])*den/rhs[j]))
           for j in np.flatnonzero(-rr.ineqlin.marginals>1e-12)]
        y=[(j,v) for j,v in y if v>0]
        upper=(sum(v*rhs[j] for j,v in y)+sum(
            int(H[a])*max(0,den*int(W[i,a])-sum(v*rows[j][a] for j,v in y))
            for a in range(21)))//den
        minupper[i]=min(minupper[i],upper)
        if upper<=int(B[i]):
            singles.append((i,y)); live[i]=False
    print(label,"rows,LP calls,closed,new residual,templates to date,fallbacks:",
          len(rows),calls,int(before-live.sum()),int(live.sum()),len(cert),len(singles),flush=True)

run_stage("35 verified seed colorings + p=1 + elementary H")
if live.any():
    for u,v in layers:
        if u+v<2: continue
        for m in (0,1,2,3,5,8,13,22,36):
            for n in (0,1,2,3,5,8,13,22,36):
                add((2,u,v,m,n),
                    [C(m,a-u)*C(n,b-v) for a,b in layers],
                    product(m+2*u,n+2*v,6-u-v))
    run_stage("with audited smaller-slack transfers")

# Only retain rows actually referenced. Store tags, not fragile row IDs.
used=sorted({t for R,I in cert for t in R}|{t for _,ys in singles for t,v in ys})
rid={t:i for i,t in enumerate(used)}
buf=bytearray()
def put(x):
    x=int(x)
    while x>=128: buf.append(128+(x&127)); x>>=7
    buf.append(x)
put(len(used))
for t in used:
    for x in tags[t]: put(x)
put(len(cert))
for R,I in cert:
    put(len(R))
    for t in R: put(rid[t])
    for j in I: put(j)
put(len(singles))
for i,y in singles:
    for x in (*ab[i],len(y)): put(x)
    for t,v in y: put(rid[t]); put(v)
print("used rows by kind:",dict(Counter(tags[t][0] for t in used)),
      "templates by size:",dict(Counter(len(R) for R,I in cert)))
enc=base64.b85encode(zlib.compress(buf,9)).decode()
print("self-contained dual template certificate, unsigned LEB128/zlib/base85:",enc)
remaining=[i for i in priority if live[i]]
print("residual zero-graph pairs:",len(remaining))
print("first near-tie misses p,q,best upper,B:",
      [(*map(int,ab[i]),int(minupper[i]),int(B[i])) for i in remaining[:20]])
if remaining:
    byp=Counter(int(ab[i,0]) for i in remaining)
    print("residual distribution p:count:",sorted(byp.items()))
print("elapsed seconds:",round(time.monotonic()-start,2))
```
