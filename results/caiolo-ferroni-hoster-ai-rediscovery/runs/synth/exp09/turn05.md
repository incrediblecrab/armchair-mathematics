```python
from itertools import product, combinations
from functools import cache
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, factorial
from time import monotonic

# Repair the failed four-corner extrapolation without assuming that either
# pencil line already contains two old points. Keep 0, 1, and >=2 as
# separate strata independently on both sides.
P = [p for p in product(range(4), repeat=4) if not p[0] and
     all(p[i] <= 1+max(p[:i]) for i in range(1,4))]
p0 = (0,1,2,3)
z = lambda p: max(p)+1
pairs = tuple(combinations(range(4),2))
up = {p:[q for q in P if all(p[i]!=p[j] or q[i]==q[j] for i,j in pairs)] for p in P}
ax = [(0,1),(2,3),(0,2)]
sides = [(0,1),(1,2),(0,2)]
def forest(p,I):
    u=list(p)
    for i in I:
        a,b=(u[j] for j in ax[i])
        if a==b: return False
        u=[a if c==b else c for c in u]
    return True
rank = (0,1,1,1,1,2,2,2,2,3)
supp = ((),sides[0],sides[1],sides[2],sides[2],*sides,(0,1,2),(0,1,2))
delta = {(p,f):max(l for l in range(rank[f]+1) for I in combinations(supp[f],l)
                    if forest(p,I)) for p in P for f in range(10)}
def arrangement(a,b,balanced=False):
    if balanced:
        m,k=a,b
        sizes=[1,m,m,k,m-k,1,1,1,3*m*m-2*m*k,1]
        through=[2*m-k,2*m-k,m,2*m]
    else:
        sizes=[1,a,b,0,0,int(a>=2),int(b>=2),0,a*b,int(a*b>0 and a+b>=3)]
        through=[b,a,0,0]
    J={0:{j:c for j,c in enumerate(sizes) if c}}
    for f,side in ((1,5),(2,6),(3,7),(4,7)):
        if sizes[f]:
            J[f]={j:c for j,c in ((f,1),(side,sizes[side]),(8,through[f-1]),(9,sizes[9])) if c}
    for f in (5,6,7,8,9):
        if sizes[f]: J[f]={g:1 for g in (f,9) if sizes[g]}
    return J

@cache
def S(n,k):
    if k<0 or k>n: return 0
    return 1 if n==0 else k*S(n-1,k)+S(n-1,k-1)
@cache
def omega(clique,h,k,d):
    if clique: return S(h,k+d)*factorial(k+d)//factorial(k)
    return comb(h,k)*factorial(d)*S(h-k,d)
def pair(i,j): return (i,j) if i<j else (j,i)

def graph(edges,neighbors):
    start=(p0,tuple(sorted(pair(*e) for e in edges)))
    rules={}; covers={}; todo=[start]
    while todo:
        t=todo.pop()
        if t in rules: continue
        p,E=t
        covers[t]=[q for q in up[p] if z(q)==z(p)-1 and any(
            q[p.index(i)]==q[p.index(j)] for i,j in E)]
        L=Counter()
        B={p[i] for i in neighbors}
        for q in up[p]:
            fn=[q[p.index(i)] for i in range(z(p))]
            qb=sorted({fn[i] for i in B})
            for d in range(len(qb)+1):
                for D in combinations(qb,d):
                    aug=set(E)
                    for b in D:
                        aug.update(combinations(sorted(i for i in B if fn[i]==b),2))
                    ok=True
                    for b in range(z(q)):
                        grp={i for i in range(z(p)) if fn[i]==b}
                        reach={min(grp)}
                        for _ in grp:
                            for i,j in aug:
                                if i in grp and j in grp and (i in reach or j in reach):
                                    reach.update((i,j))
                        if reach!=grp: ok=False; break
                    if not ok: continue
                    e1={pair(fn[i],fn[j]) for i,j in E if fn[i]!=fn[j]}
                    e1.update(pair(i,j) for i in D for j in qb if i!=j)
                    w=(q,tuple(sorted(e1)))
                    L[w,d]+=1
                    if w not in rules and w!=t: todo.append(w)
        rules[t]=L
    return start,rules,covers

def solver(n,G,clique):
    start,rules,covers=G
    r,H=n-1,n-4
    W=2+r*(1+(comb(n,2)+100).bit_length()); X=1<<W
    @cache
    def weights(ds,h):
        return tuple(sum(c*omega(clique,h,k,d) for d,c in ds) for k in range(h+1))
    def solve(a,b,bal=False):
        assert (3*a if bal else a+b)<=100
        J=arrangement(a,b,bal)
        ts=[(o,f) for o in rules for f in J
            if all(delta[o[0],g]>delta[o[0],f] for g in J[f] if rank[g]==rank[f]+1)
            and all(1+delta[q,f]>delta[o[0],f] for q in covers[o])]
        off={(o,f):z(o[0])-1-delta[o[0],f] for o,f in ts}
        U={t:[None]*(H+1) for t in ts}
        succ={}
        for o,f in ts:
            grouped=defaultdict(Counter)
            for (v,d),c in rules[o].items():
                for g,mul in J[f].items():
                    if (v,g) in off: grouped[v,g][d]+=c*mul
            succ[o,f]=[(off[w],U[w],tuple(sorted(ds.items()))) for w,ds in grouped.items()]
        for d,h,t in sorted((h+off[t],h,t) for t in ts for h in range(H+1)):
            V=[0]*d
            for j,L,ds in succ[t]:
                weights0=weights(ds,h)
                for k in range(min(h,d-j-1)+1):
                    if weights0[k]: V[k+j]+=weights0[k]*L[k]
            v=sum((a<<(W*(d-i+1)))-a for i,a in enumerate(V) if a)
            U[t][h]=(1<<(W*d))-v//(X-1)
        val=(-1)**r*U[start,0][H]
        c=[(val>>(W*i))&(X-1) for i in range(r)]
        assert val>>(W*r)==0 and c==c[::-1] and min(c)>0
        g=[]
        for i in range((r-1)//2+1):
            g.append(c[i]-sum(v*comb(r-1-2*j,i-j) for j,v in enumerate(g)))
        return g
    return solve

def lin(terms):
    terms=list(terms)
    return [sum(a*b for (a,_),b in zip(terms,col)) for col in zip(*(g for _,g in terms))]
def sg(g,p,q):
    a,b=g[-1],1
    for v in reversed(g[:-1]):
        b*=q; a=b*v-p*a
    return (a>0)-(a<0)
def sep(gs):
    out=[Fraction(0)]; last=1
    assert all(g[0]>0 for g in gs)
    for e in range(-130,21):
        for i in range(32,64):
            p,q=i<<max(0,e),32<<max(0,-e)
            if all(sg(g,p,q)==-last for g in gs):
                out.append(Fraction(p,q)); last=-last
                if len(out)==len(gs[0]): return out
    return out

n=75
cross={(i,j) for i in (0,1) for j in (2,3)}
cases=[
    ("K2,73",cross,(0,1),False,2**73-1),
    ("K2,73+uv",cross|{(0,1)},(0,1),False,2**73),
    ("K75-uv",set(pairs)-{(0,1)},range(4),True,factorial(74)-factorial(73)),
    ("K74 plus leaf v at u",{(0,1),(0,2),(0,3),(2,3)},(0,2,3),True,factorial(73)),
    ("K75 minus uv and ab",set(pairs)-{(0,1),(2,3)},range(4),True,
     factorial(74)-2*factorial(73)+factorial(72)),
]
for name,E,B,C,mu in cases:
    t=monotonic()
    run=solver(n,graph(E,B),C)
    grid={(i,j):run(i,j) for i in range(4) for j in range(4)}
    assert grid[0,0][0]==mu
    # In a >=2 stratum the allowed flat types and closure tests are fixed.
    # An arrangement flag has at most one point and one line. Counts of
    # points, lines, or incident pairs are separately affine in each size.
    def delta1(i):
        return [(1,i)] if i<3 else [(1,3),(-1,2)]
    R={(i,j):lin((c*d,grid[a,b]) for c,a in delta1(i) for d,b in delta1(j))
       for i,j in grid}
    def basis(a):
        return [(1,a)] if a<2 else [(1,2),(a-2,3)]
    def predict(a,b):
        return lin((v*w,R[i,j]) for v,i in basis(a) for w,j in basis(b))
    for a,b in ((0,6),(5,1),(5,7)):
        assert predict(a,b)==run(a,b)
    print(name,"uncorrected A=2 error (true minus naive), first 2 gamma coefficients:",
          lin([(1,grid[2,0]),(-2,grid[1,0]),(1,grid[0,0])])[:2],flush=True)
    family=list(R.values())
    if not name.startswith("K2,73"):
        for bal in (False,True):
            g3,g4,g5=[run(m,m if bal else 0,True) for m in (3,4,5)]
            family.extend([g3,lin([(1,g4),(-1,g3)]),lin([(1,g5),(-2,g4),(1,g3)])])
    # Differences which vanish identically need no sign test.
    family=[g for g in family if any(g)]
    pts=sep(family)
    print(name,"number of rays",len(family),"common alternating gaps",len(pts)-1,
          "of 36; first and last positive t:",str(pts[1]) if len(pts)>1 else "-",
          str(pts[-1]),"seconds",round(monotonic()-t,1),flush=True)
    if len(pts)!=37:
        for a,b in ((0,0),(2,2),(5,1),(1,50),(20,17),(10**12,10**8)):
            print("actual pencil",a,b,"gaps",len(sep([predict(a,b)]))-1,flush=True)
```
