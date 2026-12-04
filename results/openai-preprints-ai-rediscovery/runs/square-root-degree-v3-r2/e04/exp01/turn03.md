```python
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from collections import Counter
from scipy.optimize import linprog

def K(n,k,a):
    return sum((-1)**i*comb(a,i)*comb(n-a,k-i)
               for i in range(max(0,k-n+a),min(a,k)+1))

def study(h):
    m=8-h
    types=[(i,j) for i in range(h+1) for j in range(m+1)]
    odd={r for r in types if sum(r)%2}
    cells=[(a,b) for a,b in types if (a,b)<(h-a,m-b)]
    def row(k,l):
        return tuple(comb(h,a)*comb(m,b)*K(h,k,a)*K(m,l,b) for a,b in cells)
    R={r:row(*r) for r in odd}
    @lru_cache(None)
    def bound(E,p,q):
        c=[p*u+q*v for u,v in zip(R[1,0],R[0,1])]
        mat=[R[r] for r in E]
        if not mat: return F(sum(map(abs,c)),128),()
        z=linprog([-v for v in c], A_eq=mat,b_eq=[0]*len(mat),bounds=(-1,1),method='highs-ds')
        assert z.success
        lam=tuple(-F(float(x)).limit_denominator(100000) for x in z.eqlin.marginals)
        val=F(sum(abs(x-sum(a*M[j] for a,M in zip(lam,mat))) for j,x in enumerate(c)),128)
        return val,tuple((r,v) for r,v in zip(E,lam) if v)
    knots=sorted({F(1)}|{F(j-l,k-i) for k,l in types for i,j in types if k!=i and F(j-l,k-i)>1})
    domains=[(x,x,x) for x in knots]+[(x,y,(x+y)/2 if y else x+1)
             for x,y in zip(knots,knots[1:]+[None])]
    def win(a,b,k,l,lo,hi):
        pts=[lo,hi]
        if k and l and b:
            x=(a*l/(b*k))**2
            if lo<x and (hi is None or x<hi): pts.append(x)
        for x in pts:
            if x is None:
                if a*a>k or (not k and not a and b*b>l): return True
            else:
                e=k*x+l-a*a*x-b*b
                if e<0 or e*e<4*a*a*b*b*x:return True
        return False
    axes=[(1,0),(0,1),(1,1)]
    normals=axes+[(2,1),(3,1),(4,1),(5,1),(6,1),(3,2),(4,3),(5,2),(1,2)]
    def cuts(S,mode):
        if mode==0: dirs=axes; E=()
        elif mode==1: dirs=normals; E=()
        elif mode==2: dirs=normals; E=tuple(sorted(r for r in odd if sum(r)>max(map(sum,S))))
        elif mode==3: dirs=axes; E=tuple(sorted(odd-S))
        else: dirs=normals; E=tuple(sorted(odd-S))
        return [(p,q,*bound(E,p,q)) for p,q in dirs]
    def check(constraints,ch,cm,k,l,lo,hi):
        amax=min(v/p for p,q,v,z in constraints if p and not q)
        # A dictator excludes all other contributing inputs.
        if ch==1 or cm==1:return True
        for au in range(h,int(min(F(h*(ch-1),ch),amax)*ch)+1):
            a=F(au,ch)
            b=min([F(m*(cm-1),cm)]+[(val-p*a)/q for p,q,val,z in constraints if q])
            b=F((b*cm).__floor__(),cm)
            if b>=F(m,cm) and win(a,b,k,l,lo,hi):return False
        return True
    stats=[0]*5; needed=Counter(); hard=[]
    for lo,hi,mid in domains:
        for cap in sorted({i*mid+j for i,j in types}):
            S=frozenset(r for r in types if r[0]*mid+r[1]<=cap)
            if not {(1,0),(0,1)}<=S:continue
            k,l=next(r for r in types if r[0]*mid+r[1]==cap)
            ch=2**(max(i+j for i,j in S if i)-1)
            cm=2**(max(i+j for i,j in S if j)-1)
            for mode in range(5):
                C=cuts(S,mode)
                if check(C,ch,cm,k,l,lo,hi):
                    stats[mode]+=1
                    if mode>=2:
                        uncond=cuts(S,1)
                        # Greedy pruning of the cap-dependent dual certificates.
                        ex=[c for c in C if c[3]]
                        for c in ex.copy():
                            less=[r for r in ex if r!=c]
                            if check(uncond+less,ch,cm,k,l,lo,hi): ex=less
                        assert check(uncond+ex,ch,cm,k,l,lo,hi)
                        for c in ex:needed[c]+=1
                    break
            else:
                hard.append((lo,hi,k,l,ch,cm))
    print("h",h,"closed by mode",stats,"unclosed",hard[:24],"total",len(hard),flush=True)
    for (p,q,v,z),n in needed.items():
        print("  cert",p,q,str(v),[(r,str(x)) for r,x in z],"used",n)
for h in range(1,8):study(h)
```
