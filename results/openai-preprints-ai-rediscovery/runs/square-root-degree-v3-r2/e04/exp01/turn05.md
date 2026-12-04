```python
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
from math import comb
from scipy.optimize import linprog

def K(n,k,a):
    return sum((-1)**i*comb(a,i)*comb(n-a,k-i)
               for i in range(max(0,k-n+a),min(a,k)+1))

def wins(A,B,k,l,lo,hi):
    def at(x):
        if x is None:
            return A*A>k if k else (A>0 or B*B>l)
        v=k*x+l-A*A*x-B*B
        return v<0 or v*v<4*A*A*B*B*x
    if at(lo) or at(hi): return True
    if not (k and l and B): return False
    x=(A*l/(B*k))**2
    return lo<x and (hi is None or x<hi) and at(x)

def check(h,m):
    types=[(i,j) for i in range(h+1) for j in range(m+1)]
    odd={r for r in types if sum(r)%2}
    cells=[(a,b) for a,b in types if (a,b)<(h-a,m-b)]
    mass=[comb(h,a)*comb(m,b) for a,b in cells]
    R={r:tuple(v*K(h,r[0],a)*K(m,r[1],b) for v,(a,b) in zip(mass,cells)) for r in odd}
    N=2**(h+m-1)
    dirs=[(1,0),(0,1),(1,1),(2,1),(3,1),(4,1),(5,1),(6,1),(3,2),(4,3),(5,2),(1,2)]
    @lru_cache(None)
    def bound(E,p,q):
        c=[p*u+q*v for u,v in zip(R[1,0],R[0,1])]
        M=[R[r] for r in E]
        if not M: return F(sum(map(abs,c)),N)
        z=linprog([-v for v in c], A_eq=M,b_eq=[0]*len(M),bounds=(-1,1),method='highs-ds')
        assert z.success
        lam=[-F(float(y)).limit_denominator(10000) for y in z.eqlin.marginals]
        return F(sum(abs(v-sum(a*r[j] for a,r in zip(lam,M))) for j,v in enumerate(c)),N)
    knots=sorted({F(1)}|{F(j-l,k-i) for k,l in types for i,j in types if k!=i and F(j-l,k-i)>1})
    domains=[(x,x,x) for x in knots]+[(x,y,(x+y)/2 if y else x+1)
             for x,y in zip(knots,knots[1:]+[None])]
    stats=Counter(); hard=[]
    for lo,hi,mid in domains:
        for cap in sorted({i*mid+j for i,j in types}):
            S={r for r in types if r[0]*mid+r[1]<=cap}
            if not {(1,0),(0,1)}<=S: continue
            k,l=next(r for r in types if r[0]*mid+r[1]==cap)
            ch=2**(max(i+j for i,j in S if i)-1)
            cm=2**(max(i+j for i,j in S if j)-1)
            stats['cases']+=1
            if min(ch,cm)==1:
                stats['dictator']+=1
                continue
            # Find all possibly winning lattice points. This test assumes
            # all remaining singletons are positive after restriction/reflection.
            def test(cuts):
                amax=min([F(h*(ch-1),ch)]+[v/p for p,q,v in cuts if not q])
                for u in range(h,int(amax*ch)+1):
                    a=F(u,ch)
                    vmax=min([m*(cm-1)]+[((s-p*a)*cm/q).__floor__() for p,q,s in cuts if q])
                    if vmax>=m and wins(a,F(vmax,cm),k,l,lo,hi):
                        return a,F(vmax,cm)
                return None
            cuts=[(p,q,bound((),p,q)) for p,q in dirs]
            if not test(cuts):
                stats['unshifted']+=1
                continue
            E=tuple(sorted(odd-S))
            cuts += [(p,q,bound(E,p,q)) for p,q in dirs]
            if not test(cuts):
                stats['dual']+=1
                continue
            witness=test(cuts)
            # If d<=3, odd-lift and pad to nine bits. On the layer with two
            # minuses the first and third Walsh moments are 5/9 and 0,
            # hence the aligned odd cubic has total singleton sum <=9/5.
            # Twice this sum is integral: 2A=3H(1)-H'(1).
            if max(map(sum,S))<=3:
                cuts.append((1,1,F(3,2)))
            if not test(cuts):
                stats['cubic']+=1
                continue
            hard.append((h,m,lo,hi,k,l,ch,cm,test(cuts)))
    return stats,hard

assert K(9,3,2)==0 and K(9,1,2)==5
for n in range(2,9):
    total=Counter(); remaining=[]
    for h in range(1,n):
        s,H=check(h,n-h); total+=s; remaining.extend(H)
    print(n,dict(total),"still open",len(remaining),flush=True)
    for x in remaining: print(x,flush=True)
```
