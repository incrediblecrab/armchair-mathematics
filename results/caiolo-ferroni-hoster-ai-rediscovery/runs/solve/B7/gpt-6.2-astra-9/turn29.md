```python
from math import factorial, floor
from itertools import combinations
from functools import lru_cache
from fractions import Fraction
import numpy as np

@lru_cache(None)
def terms(r):
    W={}
    for k in range((r+1)//2):
        for S in combinations(range(1,r-1),k):
            if any(j==i+1 for i,j in zip(S,S[1:])):continue
            for z in range(1<<k):
                t=tuple(s for j,s in enumerate(S) if z>>j&1)
                if t not in W:W[t]=[0]*((r+1)//2)
                W[t][k]+=(-1)**(k-len(t))
    return [(tuple(zip((0,)+t,t+(r,))),[(i,c) for i,c in enumerate(w) if c]) for t,w in W.items()]
def gam(a):
    r=len(a);acc=[0]
    for v in a:acc.append(acc[-1]+v)
    B=[[1]*(r+1) for i in a]
    for i in range(r):
        for j in range(i+1,r+1):B[i][j]=B[i][j-1]*(acc[j]-acc[i])
    g=[0]*((r+1)//2);N=factorial(sum(a))
    for blocks,w in terms(r):
        den=1
        for i,j in blocks:den*=B[i][j]
        assert N%den==0
        v=N//den
        for k,m in w:g[k]+=m*v
    return g
def solve(n,r):
    A=[];G=[];roots=[];bounds=[]
    for cuts in combinations(range(2,n),r-2):
        a=tuple(j-i for i,j in zip((0,1)+cuts,(1,)+cuts+(n,)))
        g=gam(a)
        assert all(v>0 for v in g)
        w=np.roots([c/g[0] for c in g[::-1]])
        assert max(abs(w.imag))<1e-8
        roots.append(sorted(w.real));G.append(g);A.append(a)
        # h_j = maximum size of a rank-j flat. Intersect such a flat
        # with this flag. At most j intersections increase strictly;
        # if exactly j increase, the first is a singleton by simplicity.
        bounds.append([(sum(a[:j]),min(n-r+j,1+sum(sorted(a,reverse=True)[:j-1]))) for j in range(2,r)])
    roots=np.array(roots);bounds=np.array(bounds);seen={}
    def work(I,depth):
        w=roots[I];a=w.max(axis=0)[:-1];b=w.min(axis=0)[1:]
        if all(a<b):
            pts=[]
            for lo,hi in zip(a,b):
                for den in range(1,100000):
                    num=floor(lo*den)+1
                    if num<hi*den:break
                else:raise ArithmeticError
                pts.append(Fraction(num,den))
            key=tuple(pts)
            if key not in seen:seen[key]=set()
            todo=set(map(int,I))-seen[key]
            for j,p in enumerate(pts):
                weights=[(-1)**(len(pts)-j)*p.numerator**k*p.denominator**(len(pts)+1-k) for k in range(len(pts)+2)]
                assert all(sum(x*y for x,y in zip(G[i],weights))>0 for i in todo)
            seen[key].update(todo)
            return True,1
        j=np.argmax(a-b)
        u=I[w[:,j].argmax()];v=I[w[:,j+1].argmin()]
        for t in range(r-2):
            for i,k in [(u,v),(v,u)]:
                cut=bounds[i,t,1]
                if cut<bounds[k,t,0]:
                    ok,n1=work(I[bounds[I,t,0]<=cut],depth+1)
                    if not ok:return False,0
                    ok,n2=work(I[bounds[I,t,1]>cut],depth+1)
                    return ok,n1+n2
        return False,0
    return work(np.arange(len(A)),0)
for n in [15,16,17]:
    print(n,[(r,solve(n,r)) for r in range(5,n+1)],flush=True)
```


