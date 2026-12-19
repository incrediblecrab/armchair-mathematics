```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, factorial, lcm, prod
from fractions import Fraction
from time import monotonic
import sympy as sp
from scipy.optimize import linprog

# Dilate the row (8,22,12), where actual allocation modes, not just
# supports, were separated. All three crossing and all six local powers
# are n. Extract both fixed half rows, retaining every allocation.
L=((1,7),(2,7),(3,7),(4,6),(4,7))
R=((0,6),(1,6),(2,4),(2,6),(4,6))
rL=(0,-1,2,-2,-1)
rR=(-2,0,-3,-1,1)
E=(1,3,5)
Z=(0,)*6

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def mul(P,Q):
    H=Counter()
    for x,c in P.items():
        for y,d in Q.items():
            H[tuple(a+b for a,b in zip(x,y))]+=c*d
    return H

def half(T,r):
    @cache
    def arc(a,b):
        if b==a+1: return {Z:1}
        if (a,b) in T+((0,7),):
            s=(T+((0,7),)).index((a,b))
            return {tuple(int(i==s) for i in range(6)):1}
        t,u,v=next((t,u,v) for t,(u,v) in enumerate(T) if a<u<b<v or u<a<v<b)
        i,j,k,l=sorted((a,b,u,v))
        P=mul(arc(i,j),arc(k,l))+mul(arc(i,l),arc(j,k))
        return {tuple(a-int(j==t) for j,a in enumerate(x)):c for x,c in P.items()}

    G=[]
    for i in E:
        G.append([(x,c,h) for h,e in enumerate(((i,7),(0,i))) for x,c in arc(*e).items()])
    G.extend([[(x,c,0) for x,c in arc(i,i+2).items()] for i in E])
    ub=prod(sum(c for x,c,h in g) for g in G)
    # Find a common supporting face. The LP is only a proposal; exact
    # nonnegative slacks and exact equality at r certify all removals.
    V=[(g,x[:5]) for g,S in enumerate(G) for x,c,h in S]
    N=len(V)
    inequalities=[list(x)+[-int(j==g) for j in range(6)]+[int(i==j) for j in range(N)]
                  for i,(g,x) in enumerate(V)]
    opt=linprog([0]*11+[-1]*N,A_ub=inequalities,b_ub=[0]*N,
                A_eq=[list(r)+[-1]*6+[0]*N],b_eq=[0],
                bounds=[(None,None)]*11+[(0,1)]*N,method="highs")
    assert opt.success
    v=[Fraction(float(x)).limit_denominator(10000) for x in opt.x[:5]]
    den=lcm(*(x.denominator for x in v))
    v=tuple(int(x*den) for x in v)
    maxima=[max(dot(v,x[:5]) for x,c,h in S) for S in G]
    assert sum(maxima)==dot(v,r)
    cols=[]
    for g,S in enumerate(G):
        merged=defaultdict(Counter)
        for x,c,h in S:
            if dot(v,x[:5])==maxima[g]: merged[x[:5],h][x[5]]+=c
        cols.extend((g,x,h,p) for (x,h),p in merged.items())
    # Counts of copies of each projected term. Each group sums to n;
    # all five projected exponents must sum to n*r.
    A=sp.Matrix.hstack(*(sp.Matrix([int(i==g) for i in range(6)]+list(x))
                         for g,x,h,p in cols))
    rhs=sp.Matrix([1]*6+list(r))
    aug,piv=A.row_join(rhs).rref()
    assert len(cols) not in piv
    free=[j for j in range(len(cols)) if j not in piv]
    den=lcm(*(int(x.q) for x in aug))
    forms=[(int(aug[i,-1]*den),tuple(-int(aug[i,j]*den) for j in free)) for i in range(len(piv))]
    print("half",T,"exposing normal",v,"terms",N,"retained projected columns",len(cols),
          "free counts",len(free),flush=True)
    for i,(g,x,h,p) in enumerate(cols):
        print(i, "group",g,"off",x,"choice",h,"z",dict(p),
              "free" if i in free else ("pivot (constant,free)/den",forms[piv.index(i)],den))
    return cols,piv,free,forms,den,ub

def fiber(data,n,W):
    cols,piv,free,forms,den,_=data
    f=len(free)
    fact=[factorial(i) for i in range(n+1)]
    numerator=fact[n]**6
    polypow=[[sum(c<<(W*q) for q,c in p.items())**i for i in range(n+1)]
             for g,x,h,p in cols]
    accum=defaultdict(int)
    valid=0
    values=[0]*len(cols)
    # Exact feasibility bounds on the remaining free counts.
    coeff=[[form[1][k] for form in forms] for k in range(f)]
    floor=[[0]*len(piv) for _ in range(f+1)]
    ceil=[[0]*len(piv) for _ in range(f+1)]
    for k in reversed(range(f)):
        floor[k]=[a+n*min(0,b) for a,b in zip(floor[k+1],coeff[k])]
        ceil[k]=[a+n*max(0,b) for a,b in zip(ceil[k+1],coeff[k])]
    def rec(k,pvals):
        nonlocal valid
        if k<f:
            low,high=0,n
            for y,a,small,big in zip(pvals,coeff[k],floor[k+1],ceil[k+1]):
                # 0 <= y+a*s+remaining <= n*den.
                l,h=-y-big,n*den-y-small
                if a<0: a,l,h=-a,-h,-l
                if a:
                    low=max(low,-((-l)//a))
                    high=min(high,h//a)
                elif not l<=0<=h: return
            for s in range(low,high+1):
                values[free[k]]=s
                rec(k+1,[y+a*s for y,a in zip(pvals,coeff[k])])
            return
        if any(y%den or not 0<=y<=n*den for y in pvals): return
        for i,y in zip(piv,pvals): values[i]=y//den
        kvec=[0,0,0]
        for (g,x,h,p),v in zip(cols,values):
            if g<3 and h: kvec[g]+=v
        multinom,rem=divmod(numerator,prod(fact[v] for v in values))
        assert not rem
        accum[tuple(kvec)]+=multinom*prod(p[v] for p,v in zip(polypow,values))
        valid+=1
    rec(0,[n*offset for offset,_ in forms])
    return accum,valid

a=half(L,rL)
b=half(R,rR)
start=monotonic()
for n in (1,2,3,4,5,6,8,10,12,16,24,32,48):
    if n>2 and (n+1)**max(len(a[2]),len(b[2]))>15000000: break
    W=((a[-1]*b[-1])**n).bit_length()+1
    mask=(1<<W)-1
    def seq(p):
        s=[]
        while p:
            s.append(p&mask)
            p>>=W
        return s
    P,leavesL=fiber(a,n,W)
    Q,leavesR=fiber(b,n,W)
    joined=0
    modes=[]
    extreme=[]
    for k,p in P.items():
        j=tuple(n-h for h in k)
        if j not in Q: continue
        wt=prod(comb(n,h) for h in k)
        u,rem=divmod(p,wt)
        assert not rem
        part=u*Q[j]
        joined+=part
        s=seq(part)
        m=max(s)
        modes.append((s.index(m),len(s)-1-s[::-1].index(m)))
        if all(h in (0,n) for h in k):
            extreme.append((k,s.index(m)-3*n,len(s)-1-s[::-1].index(m)-3*n))
    row=seq(joined)
    lo=next(i for i,v in enumerate(row) if v)
    row=row[lo:]
    qmin=lo-3*n
    if n==1: assert (qmin,row)==(-1,[8,22,12])
    rr,q=min((Fraction(y*y,x*z),qmin+i) for i,(x,y,z) in enumerate(zip(row,row[1:],row[2:]),1)
             if x*z)
    print("n",n,"half count assignments",leavesL,leavesR,"joined allocations",len(modes),
          "support", (qmin,qmin+len(row)-1),"min ratio",rr if n<=4 else (10**6*rr)//1_000_000 if False else int(10**6*rr),
          "at",q,"extreme allocation mode intervals",sorted(extreme),
          "full coefficients" if n<=3 else "internal zeros",row if n<=3 else row.count(0),flush=True)
    if 0 in row or rr<1:
        print("CANDIDATE n",n,"scaled exponents",rL,rR,"qmin",qmin,"whole row",row)
        break
    if monotonic()-start>120: break
```
