```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

# Put p at vertical infinity. Up to relabeling we can fix the order of the
# points within each vertical class. Use an unknown trit for the determinant
# of each triple on three different columns. Test the cover and orientations
# jointly, without fixing a one-color matroid or numerical column spacings.
def test(word, budget):
    X=[]; Y=[]; col=[]; cols=[]
    for h,(c,s) in enumerate(word):
        cols.append(list(range(len(X),len(X)+s)))
        X.extend([h]*s); Y.extend(range(s)); col.extend([c]*s)
    n=len(X)
    clauses=[[1]]
    nv=1
    def var():
        nonlocal nv
        nv+=1
        return nv
    def add(*xs):
        if 1 in xs: return
        xs=tuple(set(xs)-{-1})
        if any(-x in xs for x in xs): return
        clauses.append(xs)
    chi={}; eq={}; zeros={}
    for i,j,k in combinations(range(n),3):
        t=i,j,k
        if X[i]==X[j] or X[j]==X[k]:
            z=(X[j]-X[i])*(Y[k]-Y[i])-(X[k]-X[i])*(Y[j]-Y[i])
            pos=1 if z>0 else -1
            neg=1 if z<0 else -1
            zero=1 if z==0 else -1
        else:
            pos,neg,zero=var(),var(),var()
            add(pos,neg,zero); add(-pos,-neg); add(-pos,-zero); add(-neg,-zero)
            zeros[t]=zero
        eq[t]=zero
        for u,v,w in ((i,j,k),(j,k,i),(k,i,j)):
            chi[u,v,w]=(pos,neg)
            chi[u,w,v]=(neg,pos)

    # Strict monotonicity in each ordinate at fixed, ordered abscissae.
    for i,j,k in zeros:
        for h,v in enumerate((i,j,k)):
            if v+1==n or X[v+1]!=X[v]: continue
            t=[i,j,k]; t[h]+=1
            lo,hi=(tuple(t),(i,j,k)) if h==1 else ((i,j,k),tuple(t))
            A,B=chi[lo],chi[hi]
            add(A[1],B[0])  # if low >= 0 then high > 0
            # The same clause says if high <= 0 then low < 0.

    center=[[] for i in range(n)]
    for i,j in combinations(range(n),2):
        if col[i]!=col[j] or X[i]==X[j]: continue
        vals=[]
        for k in range(n):
            if col[k]==col[i]: continue
            z=eq[tuple(sorted((i,j,k)))]
            vals.append(z); center[k].append(z)
        add(*vals)
        for u,v in combinations(vals,2): add(-u,-v)
    for g in center: add(*g)

    # For each point i, the finite slopes to all other columns must form a
    # total preorder. For ties use <= transitivity, not just strict cycles.
    for i in range(n):
        J=[j for j in range(n) if X[j]!=X[i]]
        le={}
        for j,k in combinations(J,2):
            pos,neg=chi[i,j,k]
            if (X[j]<X[i]) != (X[k]<X[i]): pos,neg=neg,pos
            le[j,k]=-neg; le[k,j]=-pos
        for t in combinations(J,3):
            for j,k,l in permutations(t):
                add(-le[j,k],-le[k,l],le[j,l])
    with Solver(name='cadical195',bootstrap_with=clauses) as so:
        so.conf_budget(budget)
        res=so.solve_limited()
        if res:
            m=set(so.get_model())
            lines=set()
            for i,j in combinations(range(n),2):
                if X[i]==X[j]: continue
                L=tuple(k for k in range(n) if k in (i,j) or eq[tuple(sorted((i,j,k)))] in m)
                if len(L)>=3: lines.add(L)
            return "survives",tuple(sorted(lines))
        return ("excluded" if res is False else "budget"),None

def parts(n,k,hi=None):
    if not k:
        if not n: yield ()
        return
    if hi is None: hi=n
    for v in range(min(hi,n-k+1),0,-1):
        for t in parts(n-v,k-1,v): yield (v,)+t

def words(a,b,nr,nb):
    # The cyclic column order is projectively defined up to reversal.
    # Moving the cut also changes some within-column orders, harmless
    # because the points within any class have no prescribed labels.
    for A in parts(a,nr,b-2):
        P=sum(u*v for u,v in combinations(A,2))
        if P<b: continue
        for B in parts(b,nb,a-2):
            Q=sum(u*v for u,v in combinations(B,2))
            if Q<a: continue
            if (2*P if nr==2 else 2*b)+(2*Q if nb==2 else 2*a)>a*b: continue
            # With exactly two classes each, every cross-class same-color
            # pair requires a separate two-leaf star; full Melchior is exact.
            if nr==nb==2 and a*b-a-b+8-2*(P+Q)<3: continue
            mult=Counter([(0,s) for s in A]+[(1,s) for s in B])
            def gen(prefix):
                if len(prefix)==nr+nb:
                    w=tuple(prefix)
                    orbits=[]
                    for z in (w,w[::-1]):
                        for i in range(len(z)):
                            rot=z[i:]+z[:i]
                            orbits.append(rot)
                            if a==b and nr==nb:
                                orbits.append(tuple((1-c,s) for c,s in rot))
                    if w==min(orbits): yield w
                    return
                for item in mult:
                    if mult[item] and (prefix or item==min(mult)):
                        mult[item]-=1
                        yield from gen(prefix+[item])
                        mult[item]+=1
            yield from gen([])

start=monotonic()
for nr,nb,top,phasecap in [(2,2,24,122),(2,3,18,70),(3,2,18,35),(3,3,16,46)]:
    t=monotonic(); cumulative=Counter()
    for total in range(8,top+1):
        counts=Counter(); stopped=False
        for a in range(3,total//2+1):
            b=total-a
            if a*b<2*total or b>a*(a-1)//2: continue
            for w in words(a,b,nr,nb):
                if monotonic()-t>phasecap or monotonic()-start>282:
                    stopped=True; break
                res,L=test(w,18000)
                counts[res]+=1
                if res=="survives" and cumulative[res]+counts[res]<=3:
                    print("ORIENTED COVER",w,L,flush=True)
            if stopped: break
        cumulative.update(counts)
        print("CLASSES",nr,nb,"colored total",total,dict(counts),
              "partial" if stopped else "sweep complete",flush=True)
        if stopped: break
    print("PHASE",nr,nb,dict(cumulative),"seconds",round(monotonic()-t,2),flush=True)
    if monotonic()-start>282: break
```
