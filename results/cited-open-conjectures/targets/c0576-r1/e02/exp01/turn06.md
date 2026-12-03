```python
from itertools import combinations, permutations, product
from functools import lru_cache
from math import comb, gcd, lcm
from collections import Counter
import numpy as np
from time import monotonic

def mask(s):
    return sum(1 << i for i in s)

E=range(8)
B=[mask((i,i+4)) for i in range(4)]
X=B[0]|B[2]
Q=[i|j for i,j in combinations(B,2) if i|j!=X]
H=sorted(Q+[mask(s) for s in combinations(E,3)
            if not any(mask(s)&q==mask(s) for q in Q)])
L=[mask(s) for s in combinations(E,2)]
aut=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}:
        continue
    for flip in product(range(2),repeat=4):
        v=[pi[p%4]+4*((p//4)^flip[p%4]) for p in E]
        aut.append({h:mask(v[p] for p in E if h>>p&1) for h in H})
cliques=[]
def extend(A,tail):
    if A and min(tuple(sorted(g[h] for h in A)) for g in aut)==A:
        cliques.append(A)
    for i,h in enumerate(tail):
        if all((h&k).bit_count()==2 for k in A) and not any(
            (h&j&k).bit_count()==2 for j,k in combinations(A,2)):
            extend(A+(h,),tail[i+1:])
extend((),H)
print("maximum-height support orbits when 2m>a:",dict(Counter(map(len,cliques))),flush=True)

# Vertices of the eligible mass polytope on [u,E]. For s nonzero
# coordinates at a vertex, total mass and s-1 marked-flat inequalities
# can be chosen tight and independent. Check the proposed rational
# vertex in integers; 0/1 determinants here are integers of order <=5.
@lru_cache(None)
def vertices(domain,total,cons):
    n=len(domain)
    M=np.array([[int(bool(S>>p&1)) for p in domain] for S,t in cons],
               dtype=np.int64).reshape(-1,n)
    rhs=np.array([t for S,t in cons],dtype=np.int64)
    V=set()
    for k in range(min(n-1,len(cons))+1):
        for sub in combinations(range(len(cons)),k):
            A=np.vstack([np.ones(n,dtype=np.int64),M[list(sub)]])
            y=np.r_[total,rhs[list(sub)]]
            for cols in combinations(range(n),k+1):
                N=A[:,cols]
                det=abs(round(np.linalg.det(N)))
                if not det:
                    continue
                z=np.rint(np.linalg.solve(N,y)*det).astype(np.int64)
                assert np.array_equal(N@z,det*y)
                if z.min()<0:
                    continue
                x=np.zeros(n,dtype=np.int64)
                x[list(cols)]=z
                if np.any(M@x<det*rhs):
                    continue
                g=gcd(det,*map(int,z))
                V.add((det//g,tuple(x//g)))
    if not V:
        return None
    d=lcm(*(q for q,x in V))
    return np.array([np.array(x)*(d//q) for q,x in V]),d

def mass(domain,total,cons,base,vals):
    total-=sum(base)
    if total<0:
        return None
    cons=tuple((S,t-sum(v for p,v in zip(domain,base) if S>>p&1)) for S,t in cons)
    V=vertices(tuple(domain),total,tuple((S,t) for S,t in cons if t>0))
    if V is None:
        return None
    W,d=V
    return (W@vals).max(axis=0)//d+np.array(base,dtype=np.int64)@vals

@lru_cache(None)
def comps(cap,d):
    if d==1:
        return np.arange(cap+1,dtype=np.int64)[:,None]
    return np.concatenate([np.column_stack((np.full(len(r),j),r))
                           for j in range(cap+1) for r in [comps(cap-j,d-1)]])

@lru_cache(None)
def directions(T):
    us=set()
    def add(v):
        g=gcd(*v)
        if g:
            us.add(tuple(x//g for x in v))
    for lo in range(len(T)):
        for hi in range(lo+1,len(T)+1):
            for f in (lambda t:1,lambda t:t,lambda t:t-1,lambda t:t*t,
                      lambda t:comb(t,3),lambda t:(t-1)*(t-2)):
                add(tuple(f(t) if lo<=i<hi else 0 for i,t in enumerate(T)))
    if len(T)<=4:
        for v in product(range(4),repeat=len(T)):
            add(v)
    return np.array(sorted(us),dtype=np.int64)

def check(a,m,A):
    top={h:min([m-1]+[a+int((h&k).bit_count()==2)-m for k in A])
         for h in H if h not in A}
    # All maximum carriers are fixed, not merely a distinguished carrier.
    b={l:int(sum(l&k==l for k in A)*m>a) for l in L}
    if any(sum(l&k==l for k in A)*(m-1)>a-1 for l in L):
        return []
    T=tuple(range(3,max(top.values())+1))
    goal=comb(a-1,3)-len(A)*comb(m,3)
    if goal<0:
        return [()]
    if not T:
        return []
    t=np.array(T)
    U=directions(T)
    f=np.array([comb(i,3) for i in T])
    def avail(rows,S):
        for j in range(len(t)-1,-1,-1):
            k=sum(h&S==S and v>=T[j] for h,v in top.items())
            rows=rows[rows[:,j:].sum(axis=1)<=k]
        return rows
    def sup(rows):
        return (U@rows.T).max(axis=1)
    def filt(rows,C,y):
        for j in range(0,len(y),32):
            rows=rows[np.all(rows@C[j:j+32].T<=y[j:j+32],axis=1)]
        return rows
    ls={}
    for l in L:
        cap=a-1-sum(l&k==l for k in A)*(m-1)
        rows=avail(comps(min(6,cap//2),len(t)),l)
        ls[l]=sup(rows[rows@(t-1)<=cap])
    pts=[]
    for p in E:
        qs=[q for q in E if q!=p]
        vals=np.array([ls[(1<<p)|(1<<q)] for q in qs])
        con=[(k,m) for k in A if k>>p&1]
        base=[b[(1<<p)|(1<<q)] for q in qs]
        y=mass(qs,a,con,base,vals)
        if y is None:
            return []
        idx=np.where(np.all(U==1,axis=1))[0][0]
        rows=avail(comps(min(17,int(y[idx])//3),len(t)),1<<p)
        rows=filt(rows,U*t,y)
        rows=filt(rows,2*U,vals.sum(axis=0))
        for k,_ in con:
            outside=np.array([not(k>>q&1) for q in qs])
            rows=filt(rows,U,vals[outside].sum(axis=0))
            rows=filt(rows,U*(t>a-m),vals[~outside].sum(axis=0))
        pts.append(rows)
    ps=np.array([sup(rows) for rows in pts])
    con=[(k,m) for k in A]
    y=mass(E,a,con,[0]*8,ps)
    if y is None:
        return []
    blocks=[U*t,3*U]
    bounds=[y,ps.sum(axis=0)]
    for k in A:
        blocks.extend([2*U*(t>a-m),U*(t>a-m),U])
        bounds.extend([sum(ps[p] for p in E if k>>p&1),
                       sum(v for l,v in ls.items() if l&k==l),
                       sum(ps[p] for p in E if not k>>p&1)])
    C=np.vstack(blocks)
    bounds=np.concatenate(bounds)
    ret=[]
    def visit(j,left,r,score):
        if j<0:
            if score<=goal:
                return
            s=np.array(r)
            pv=np.array([sup(rows[(rows<=s).all(axis=1)]) for rows in pts])
            if np.all(U@(t*s)<=mass(E,a,con,[0]*8,pv)):
                ret.append(tuple(r))
            return
        col=C[:,j]
        use=col>0
        nmax=min(sum(v>=T[j] for v in top.values())-sum(r),
                 int(np.min(left[use]//col[use])))
        for n in range(nmax+1):
            r[j]=n
            visit(j-1,left-n*col,r,score+n*int(f[j]))
            r[j]=0
    visit(len(t)-1,bounds,[0]*len(t),0)
    return ret

# These are the only maximum heights not excluded at each a by turn 5.
# At 2m>a+1 no two maxima are possible even on a line.
start=monotonic()
for a,m in [(7,4),(9,5),(11,6),(13,7),(14,8)]:
    hist=Counter()
    examples=[]
    for A in cliques:
        if len(A)>1 and 2*m>a+1:
            continue
        rows=check(a,m,A)
        if rows:
            hist[len(A)]+=len(rows)
            examples.append((A,rows[0]))
    print("a,m",a,m,"survivors by number of maxima",dict(hist),
          "examples (counts from t=3 upward)",examples[:4],
          "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>160:
        break
```
