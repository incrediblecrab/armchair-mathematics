```python
from itertools import combinations, permutations
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# Test an all-height strengthening: is the reduced class nef on the blowup
# of the plane at <=6 general points? Its nontrivial (-1)-curve tests are
# the pair sums and (for six points) five-point sums. No volume cutoff.
def experiment(nt):
    E=frozenset(range(1,8))
    P=list(map(frozenset,combinations(sorted(E),2)))
    tri=sorted({frozenset((i,j,i^j)) for i,j in P},key=sorted)
    H=tri+[E-t for t in tri]; T=tri[0] if nt==3 else E-tri[0]
    I=[i for i,k in enumerate(P) if k<=T]; O=[i for i,k in enumerate(P) if not k<=T]
    ti=H.index(T)
    G=[dict(zip(sorted(E),p)) for p in permutations(sorted(E))
       if {p[i-1] for i in T}==T and all(frozenset(p[i-1] for i in t) in tri for t in tri)]
    maps=[[P.index(frozenset(g[v] for v in k)) for k in P] for g in G]
    pencil={i:[j for j,A in enumerate(H) if P[i]<=A] for i in range(21)}
    vis={k:{i:j for j in pencil[k] for i in I if P[i]<=H[j]} for k in O}
    # Two selected exterior lines must lie in ONE common plane meeting T in
    # a line. If one crosses T at p and the other is disjoint, apply [p,E]
    # to the plane spanned by p and the latter: if it meets T only at p, all
    # outside mass lies on the crossing line. Otherwise use uniqueness of e=2.
    # Two disjoint-from-T selected lines meet by the empty flag; two crossing
    # lines use their two central endpoints and uniqueness of e=2.
    supports=[]
    def visit(s,rest,common):
        if all(tuple(s)<=tuple(sorted(m[k] for k in s)) for m in maps): supports.append(s)
        for t,k in enumerate(rest):
            w=common if P[k]&T else common&P[k]
            if w and all(not (P[k]&P[v]&T) and
                         any(P[k]|P[v]<=A and len(A&T)==2 for A in H)
                         and all(vis[k][i]==vis[v][i] for i in vis[k].keys()&vis[v].keys()) for v in s):
                visit(s+[k],rest[t+1:],w)
    visit([],O,E-T)
    # Variables: 21 c, 14 b, |I| relaxed mark indicators, 7 empty masses,
    # 42 point-flag masses. All variables nonnegative.
    z={i:35+j for j,i in enumerate(I)}
    w=35+len(I); wp=w+7; n=wp+42
    h=21+ti
    def unit(col):
        x=np.zeros(n,dtype=np.int64); x[col]=1; return x
    e=[unit(j) for j in range(n)]
    base=[]
    def put(v,b=0): base.append((v,b))
    put(-e[h],-1)
    for j,A in enumerate(H):
        put(e[21+j]-e[h])
        if len(A&T)<2: put(e[21+j],2)
        for p in A: put(sum(e[i] for i,k in enumerate(P) if p in k and k<=A)-e[21+j])
        for i,k in combinations([i for i in range(21) if P[i]<=A],2):
            if not P[i]&P[k]: put(e[i]+e[k]-e[21+j])
    for i,js in pencil.items():
        put(sum(e[21+j] for j in js)-2*e[i]-e[h],2)
    for i in I:
        js=[j for j in pencil[i] if j!=ti]
        put(e[z[i]],1)
        put(2*e[z[i]]+2*e[i]-sum(e[21+j] for j in js))
    for k in O: put(e[k],2)
    ew={p:e[w+p-1] for p in E}
    def eq(x,b): put(x,b); put(-x,-b)
    eq(sum(ew.values())-e[h],2)
    for F,j in zip(P+H,range(35)): put(e[j]-sum(ew[p] for p in F))
    for p in sorted(E):
        u={v:e[wp+6*(p-1)+j] for j,v in enumerate(sorted(E-{p}))}
        eq(sum(u.values())-e[h],2)
        for F,j in zip(P+H,range(35)):
            if p in F: put(e[j]-sum(u[v] for v in F-{p}))
    stats=Counter(); fails={}; cache={}
    def feasible(rows):
        # A common nonnegative slack makes every LP feasible. Certify the
        # sign of its optimum by exact rational primal or integer dual.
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
            stats["Farkas cuts"]+=1
            return None
        d,x=exact(sol.x[:-1])
        assert (x>=0).all() and (A@x<=d*B).all()
        return d,x
    for S in supports:
        stab=[m for m in maps if {m[k] for k in S}==set(S)]
        forced={i:j for k in S for i,j in vis[k].items()}
        mult={i:sum(i in vis[k] for k in S) for i in I}
        assert sum(t*(t-1)//2 for t in mult.values())==len(S)*(len(S)-1)//2
        rows=base.copy()
        for k in O: rows.append((-e[k],-2) if k in S else (e[k],1))
        for i,j in forced.items():
            rows.extend([(-e[z[i]],-1),(e[i]-e[21+j],-2)])
        for k,t in [(2,1)]+([(5,2)] if nt==4 else []):
            for U in combinations(I,k):
                if any(U>tuple(sorted(m[i] for i in U)) for m in stab): continue
                stats["test orbits"]+=1
                # t*d-sum(r_i)<=-1, d=h+1-|S|, r_i=c_i+delta_i-m_i.
                bad=(t*e[h]-sum(e[i]+e[z[i]] for i in U),
                     -1-t*(1-len(S))-sum(mult[i] for i in U))
                def branch(extra,fixed):
                    f=feasible(rows+[bad]+extra)
                    if f is None: return
                    den,x=f
                    for i in U:
                        if i in forced or i in fixed or x[z[i]]==0: continue
                        js=[j for j in pencil[i] if j!=ti]
                        if max(x[21+j]-x[i] for j in js)==2*den: continue
                        stats["mark branches"]+=1
                        branch(extra+[(e[z[i]],0)],fixed|{i})
                        for j in js: branch(extra+[(e[i]-e[21+j],-2)],fixed|{i})
                        return
                    stats["unexcluded rational leaves"]+=1
                    kk=(k,len(S))
                    if kk not in fails:
                        fails[kk]=(S,U,den,x[h],x[I].tolist(),[x[21+j] for j in range(14)])
                branch([],set())
    print("T",sorted(T),"support orbits",dict(Counter(map(len,supports))),
          "all-height linear tests",dict(stats),"first relaxation failures",fails,flush=True)
experiment(3)
experiment(4)
```
