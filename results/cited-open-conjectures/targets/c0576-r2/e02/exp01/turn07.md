```python
from itertools import combinations, permutations
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# For a reduced isotropic class (d;r)=t(k;f), Q=1-t. Thus only t>=2
# matters. Exclude pencils violating a projected-line inequality and
# independently certify the lift F of every remaining primitive pencil.
def run(nt):
    E=frozenset(range(1,8))
    P=list(map(frozenset,combinations(sorted(E),2)))
    tri=sorted({frozenset((i,j,i^j)) for i,j in P},key=sorted)
    H=tri+[E-t for t in tri]; T=tri[0] if nt==3 else E-tri[0]
    I=[i for i,K in enumerate(P) if K<=T]; O=[i for i in range(21) if i not in I]
    F0=frozenset()
    flats=[F0]+[frozenset([p]) for p in sorted(E)]+P+H+[E]
    intervals=[(A,B,[J for J in flats if A<J<B]) for A in flats for B in flats if A<B]
    G=[dict(zip(sorted(E),p)) for p in permutations(sorted(E))
       if {p[i-1] for i in T}==T and all(frozenset(p[i-1] for i in t) in tri for t in tri)]
    maps=[[P.index(frozenset(g[v] for v in K)) for K in P] for g in G]
    pencil={i:[j for j,A in enumerate(H) if P[i]<=A] for i in range(21)}
    vis={k:{i:j for j in pencil[k] for i in I if P[i]<=H[j]} for k in O}
    supports=[]
    def visit(s,rest,common):
        if all(tuple(s)<=tuple(sorted(m[k] for k in s)) for m in maps): supports.append(s)
        for t,k in enumerate(rest):
            w=common if P[k]&T else common&P[k]
            if w and all(not (P[k]&P[v]&T) and any(P[k]|P[v]<=A and len(A&T)==2 for A in H)
                         and all(vis[k][i]==vis[v][i] for i in vis[k].keys()&vis[v].keys()) for v in s):
                visit(s+[k],rest[t+1:],w)
    visit([],O,E-T)
    fibers=[(1,tuple(int(i==j) for i in I)) for j in I]
    fibers += [(2,tuple(int(i in u) for i in I)) for u in combinations(I,4)]
    if len(I)==6: fibers += [(3,tuple(1+int(i==j) for i in I)) for j in I]
    good=set(); denmax=0
    for k,f in fibers:
        if any(sum(f[I.index(i)] for i in vis[v])>k for v in O): continue
        c=[f[I.index(i)] if i in I else 0 for i in range(21)]
        b=[k if A==T else sum(c[i] for i in I if P[i]<=A) for A in H]
        heights=dict(zip(flats,[0]*8+c+b+[k]))
        for A,B,mid in intervals:
            if not mid: continue
            atoms=sorted(B-A)
            inc=np.array([[int(v in J) for v in atoms] for J in mid])
            rhs=np.array([heights[J]-heights[A] for J in mid]); tot=heights[B]-heights[A]
            sol=linprog(np.zeros(len(atoms)),A_ub=-inc,b_ub=-rhs,A_eq=[np.ones(len(atoms))],
                        b_eq=[tot],bounds=(None,None),method='highs')
            assert sol.success
            w=[Fraction(float(z)).limit_denominator(10000) for z in sol.x]
            assert sum(w)==tot and all(sum(x for v,x in zip(atoms,w) if v in J)>=r for J,r in zip(mid,rhs))
            denmax=max(denmax,lcm(*(x.denominator for x in w)))
        good.add((k,f))
    # Integer Farkas certificates exclude the other primitive fibers at every
    # multiplicity t>=2. Mark choices are branched only if a relaxation uses
    # a positive, unforced indicator without an actual increment of two.
    delta={i:35+j for j,i in enumerate(I)}
    w=35+len(I); wp=w+7; tc=wp+42; n=tc+1; ti=H.index(T); h=21+ti
    e=np.eye(n,dtype=np.int64)
    base=[]
    def put(v,b=0): base.append((v,b))
    def eq(v,b=0): put(v,b);put(-v,-b)
    put(-e[h],-1); put(-e[tc],-2)
    for j,A in enumerate(H):
        put(e[21+j]-e[h])
        if len(A&T)<2: put(e[21+j],2)
        for p in A: put(sum(e[i] for i,K in enumerate(P) if p in K and K<=A)-e[21+j])
        for i,k in combinations([i for i in range(21) if P[i]<=A],2):
            if not P[i]&P[k]: put(e[i]+e[k]-e[21+j])
    for i,js in pencil.items(): put(sum(e[21+j] for j in js)-2*e[i]-e[h],2)
    for i in I:
        js=[j for j in pencil[i] if j!=ti]
        put(e[delta[i]],1); put(2*e[delta[i]]+2*e[i]-sum(e[21+j] for j in js))
    ew={p:e[w+p-1] for p in E}
    eq(sum(ew.values())-e[h],2)
    for F,j in zip(P+H,range(35)): put(e[j]-sum(ew[p] for p in F))
    for p in sorted(E):
        u={v:e[wp+6*(p-1)+j] for j,v in enumerate(sorted(E-{p}))}
        eq(sum(u.values())-e[h],2)
        for F,j in zip(P+H,range(35)):
            if p in F: put(e[j]-sum(u[v] for v in F-{p}))
    counts=Counter(); failures=[]
    def feas(rows):
        A=np.array([v for v,b in rows]); B=np.array([b for v,b in rows])
        mat=csr_matrix(np.column_stack((A,-np.ones(len(A),dtype=np.int64))))
        sol=linprog([0]*n+[1],A_ub=mat,b_ub=B,bounds=(0,None),method='highs')
        assert sol.success
        def exact(vals):
            f=[Fraction(float(x)).limit_denominator(10000) for x in vals]
            d=lcm(*(x.denominator for x in f))
            return d,np.array([int(x*d) for x in f],dtype=np.int64)
        if sol.x[-1]>1e-8:
            d,y=exact(-sol.ineqlin.marginals)
            assert (y>=0).all() and (y@A>=0).all() and y@B<0
            counts["Farkas leaves"]+=1
            return None
        d,x=exact(sol.x[:-1])
        assert (x>=0).all() and (A@x<=d*B).all()
        return d,x
    for S in supports:
        stab=[m for m in maps if {m[v] for v in S}==set(S)]
        forced={i:j for v in S for i,j in vis[v].items()}
        mult={i:sum(i in vis[v] for v in S) for i in I}
        rows=base.copy()
        for v in O:
            rows.append((e[v],2 if v in S else 1))
            if v in S: rows.append((-e[v],-2))
        for i,j in forced.items(): rows.extend([(-e[delta[i]],-1),(e[i]-e[21+j],-2)])
        for k,f in fibers:
            if (k,f) in good or any(f>tuple(f[I.index(m[i])] for i in I) for m in stab): continue
            counts["bad-pencil orbits"]+=1
            constraints=[(e[h]-k*e[tc],len(S)-1)]
            for i,fi in zip(I,f): constraints.append((e[i]+e[delta[i]]-fi*e[tc],mult[i]))
            rs=rows+constraints+[(-v,-b) for v,b in constraints]
            def branch(extra,fixed):
                res=feas(rs+extra)
                if res is None: return
                den,x=res
                for i in I:
                    if i in forced or i in fixed: continue
                    js=[j for j in pencil[i] if j!=ti]
                    v=x[delta[i]]; mx=max(x[21+j]-x[i] for j in js)
                    if (v==0 and mx<=den) or (v==den and mx==2*den): continue
                    counts["mark branches"]+=1
                    branch(extra+[(e[delta[i]],0)]+[(e[21+j]-e[i],1) for j in js],fixed|{i})
                    for j in js: branch(extra+[(-e[delta[i]],-1),(e[i]-e[21+j],-2)],fixed|{i})
                    return
                failures.append((S,k,f,den,int(x[tc]),int(x[h]),x[I].tolist(),x[21:35].tolist()))
            branch([],set())
    print("T",sorted(T),"lift-certified fibers by degree",dict(Counter(k for k,f in good)),
          "of",dict(Counter(k for k,f in fibers)),"max witness denominator",denmax,
          "all-height obstruction tests",dict(counts),"unexcluded",len(failures),failures[:3],flush=True)

run(3)
run(4)
```
