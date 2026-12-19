```python
from itertools import combinations, permutations, product
from math import comb
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

E,H,R,a=2047,47,7,8
def pts(m): return [i for i in range(11) if m>>i&1]
def sub(m,k): return [sum(1<<i for i in x) for x in combinations(pts(m),k)]
old=sorted({((h<<i)|(h>>(11-i)))&E for h in (47,115,155,213,233,331) for i in range(11)})
K=sorted(set(old)-{H}|set(sub(H,4)))
T=sub(E,3)
through=sorted(h for h in old if h!=H and h&R==R)
A,B,C=map(pts,(R,H^R,E^H))
grp=[]
for aa,bb,cc in product(permutations(A),permutations(B),permutations(C)):
    pi=dict(zip(A+B+C,aa+bb+cc))
    def im(m): return sum(1<<pi[j] for j in pts(m))
    if all(im(h) in old for h in old): grp.append([im(m) for m in range(2048)])

def get(P,z):
    ts=[u for u in T if u&P==P]
    hs=[h for h in K if h&P==P]
    tv=np.array([3 if u==R else 0 for u in ts],dtype=int)
    # Pairwise demands over the meet of any flat with a fixed flat.
    def tmax(u):
        if u&H==u and u!=R: return 0
        return min([3]+[a-b for h,b in z.items() if h&u!=u])
    def hmax(h):
        if h in z: return z[h]
        return min([4]+[a-b+(tmax(h&g) if (h&g).bit_count()==3 else 0)
                         for g,b in z.items() if h!=g])
    tc=np.array([tmax(u) for u in ts])
    hc=np.array([hmax(h) for h in hs])
    norm=[i for i,h in enumerate(hs) if h not in z and hc[i]>=4]
    free=[k for k,u in enumerate(ts) if u!=R and tc[k]>=3]
    inc=np.array([[h&u==u for h in hs] for u in ts],dtype=int)
    den=inc.sum(axis=1)-1
    # Compatible disjoint demands: flat subsets in the contraction by P,
    # including singleton minima on uncovered elements.
    pack=[]
    for n in [1,2,3]:
        for I in combinations(range(len(hs)),n):
            if any((hs[i]&hs[j])!=P for i,j in combinations(I,2)):continue
            covered=0
            for i in I: covered|=hs[i]
            unc=[k for k,u in enumerate(ts) if u&covered!=u]
            pack.append((list(I),unc))
    best=0
    for n in range((a-int(tv.sum()))//3+1):
        for S in combinations(free,n):
            lo=tv.copy()
            if S: lo[list(S)]=3
            cap=np.where(lo==3,3,np.minimum(tc,2))
            b0=np.array([z.get(h,0) for h in hs])
            b0=np.maximum(b0,lo@inc)
            if np.any(b0>hc): continue
            # A fixed high pentad forces a triple at its meet with each
            # other pentad when their demands exceed a.
            def implied(h,bb,u):
                return max([0]+[bb+v-a for g,v in z.items() if h&g==u and g!=h])
            potential=[]
            for i in norm:
                if all(implied(hs[i],4,u)<=cap[k] for k,u in enumerate(ts)):
                    potential.append(i)
            if any(b0[i]>=4 and i not in potential for i in norm): continue
            bits=((np.arange(1<<len(potential))[:,None]>>np.arange(len(potential)))&1).astype(int)
            b=np.zeros((len(bits),len(hs)),int)+b0
            if potential: b[:,potential]=np.maximum(b[:,potential],4*bits)
            # Never omit forced 4s.
            capb=np.zeros_like(b)+hc
            for i in norm: capb[:,i]=3
            if potential: capb[:,potential]+=bits
            tl=np.zeros((len(bits),len(ts)),int)+lo
            for k,u in enumerate(ts):
                for i,h in enumerate(hs):
                    vs=[v for g,v in z.items() if h&g==u and h!=g]
                    if vs: tl[:,k]=np.maximum(tl[:,k],b[:,i]+max(vs)-a)
            select=np.arange(len(bits))
            for _ in range(9):
                ok=(b<=capb).all(axis=1)&(tl<=cap).all(axis=1)&(tl.sum(axis=1)<=a)
                if not ok.all():
                    b,capb,tl,select=b[ok],capb[ok],tl[ok],select[ok]
                if not len(b): break
                nb=np.maximum(b,tl@inc)
                sums=nb@inc.T
                nt=np.maximum(tl,(sums-a+den-1)//den)
                if np.array_equal(nb,b) and np.array_equal(nt,tl):break
                b,tl=nb,nt
            if not len(b): continue
            sums=b@inc.T
            ok=(b<=capb).all(axis=1)&(tl<=cap).all(axis=1)
            for I,U in pack:
                ok &= b[:,I].sum(axis=1)+tl[:,U].sum(axis=1)<=a
                if not ok.any(): break
            if not ok.any():continue
            # Charge only unknown costs. All terms involving R and the
            # five frozen positive hyperplanes are evaluated once, exactly.
            cost=9*bits[select].sum(axis=1)
            for k in S: cost+=16*np.maximum(0,a+8-sums[:,k])
            best=max(best,int(cost[ok].max()))
    return F(best,144)

def ub(P,obj,z):
    js=pts(E^P)
    data=[(m,b) for m,b in dict(z,**{}).items() if b and m&P==P]+([(R,3)] if R&P==P else [])
    mat=np.array([[int(m>>j&1) for j in js] for m,b in data],int).reshape(-1,len(js))
    rhs=[v for m,v in data]
    c=[obj[j] for j in js]
    sol=linprog([-float(v) for v in c],A_ub=-mat,b_ub=-np.array(rhs),
                A_eq=np.ones((1,len(js))),b_eq=[a],bounds=(0,None),method="highs")
    assert sol.success
    y=[max(F(0),F(float(-v)).limit_denominator(100000)) for v in sol.ineqlin.marginals]
    return a*max(c[i]+sum(y[k]*int(mat[k,i]) for k in range(len(y))) for i in range(len(c)))-sum(v*b for v,b in zip(y,rhs))
for d in product(range(4),repeat=3):
    if list(d)!=sorted(d) or sum(d)>3: continue
    z={h:4 if h&R==R else 0 for h in sub(H,4)}
    z.update({h:3+n for h,n in zip(through,d)})
    g=[p for p in grp if all(z[p[h]]==v for h,v in z.items())]
    val={}
    for P in sub(E,2):
        rep=min(p[P] for p in g)
        if rep not in val: val[rep]=get(rep,z)
        val[P]=val[rep]
    w={j:ub(1<<j,{i:val[(1<<i)|(1<<j)] for i in pts(E^(1<<j))},z) for j in pts(E)}
    var=ub(0,w,z)
    base=comb(a-1,4)+4-a+sum(d)-sum(comb(3+n,4) for n in d)
    print("a=8 d / fixed Q / upper bound on variable loss / lower bound on Q:",
          d,base,var,base-int(var),flush=True)
```
