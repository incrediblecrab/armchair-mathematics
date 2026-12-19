```python
from itertools import product, combinations
from functools import lru_cache
from random import Random
from time import monotonic
from pysat.solvers import Solver

def legal(k, a, b, c, e):
    if k >= 4:
        return True
    p,q,s,t = (a,c,b,e) if k < 2 else (b,e,a,c)
    return s not in (p,q) and t not in (p,q) and (
        p == q or (s != t) == bool(k % 2))

def check_five():
    # Expand the uniform even AC lock belt; check actual open neighborhoods.
    n = 5
    rim = [0,1,0,1,2]
    for cap in (False, True):
        colors = [rim[(i-r)%n] for r in range(3) for i in range(n)] + [3]
        N = [set() for _ in colors]
        def vertex(c):
            colors.append(c); N.append(set())
            return len(N)-1
        def edge(v,w):
            N[v].add(w); N[w].add(v)
        def triangle(v,w,u,guard):
            edge(v,w); edge(w,u); edge(u,v)
            if guard:
                z = vertex(next(iter(set(range(4))-{colors[v],colors[w],colors[u]})))
                for a in (v,w,u): edge(z,a)
        for i in range(n):
            triangle(15,i,(i+1)%n,cap)
        for r,i in product(range(2),range(n)):
            j=(i+1)%n
            a,b,c,e=r*n+i,r*n+j,(r+1)*n+j,(r+1)*n+i
            z=vertex(min(set(range(4))-{colors[a],colors[b],colors[c],colors[e]}))
            for p in (a,c):
                triangle(p,b,z,True); triangle(p,z,e,True)
        seen = [len({colors[w] for w in neigh}) for neigh in N]
        assert all(s>=min(3,len(neigh)) for s,neigh in zip(seen,N))
        print("expanded five-sector belt:", "guarded" if cap else "bare",
              "V,E,min_seen",len(N),sum(map(len,N))//2,min(seen),flush=True)

def seams(d, cap, targets):
    tic=monotonic()
    rng=Random(2026+d)
    lines=[x for x in product(range(4),repeat=d+1)
           if x[0]<3 and all(a!=b for a,b in zip(x,x[1:]))]
    words=list(product(range(6),repeat=d))
    def base(x):
        return tuple((1<<(3 if j==0 else x[j-1])) |
                     ((1<<x[j+1]) if j<d else 0) for j in range(d+1))
    def norm(a): return 15 if a.bit_count()>=3 else a
    S={x:{base(x)} for x in lines}
    rec=[]
    for t,w in enumerate(words):
        for x,y in product(lines,repeat=2):
            if x[0]==y[0]: continue
            L=[a|1<<v for a,v in zip(base(x),y)]
            R=[a|1<<v for a,v in zip(base(y),x)]
            for j,k in enumerate(w):
                a,b,c,e=x[j],y[j],y[j+1],x[j+1]
                if not legal(k,a,b,c,e): break
                if k<4: L[j]=L[j+1]=R[j]=R[j+1]=15
                elif k==4: L[j]|=1<<c; R[j+1]|=1<<a
                else: L[j+1]|=1<<b; R[j]|=1<<e
            else:
                l,r=tuple(map(norm,L)),tuple(map(norm,R))
                rec.append((t,x,l,y,r)); S[y].add(r)
    seam=tuple(range(d+1))
    init=base(seam)
    init=init[:-1]+(init[-1]|1<<(2 if d==1 else 0),)
    S[seam].add(init)
    states=[(x,p) for x in lines for p in sorted(S[x])]
    N=len(states)
    ix={s:i for i,s in enumerate(states)}
    rows=[[0]*N for _ in words]
    def dom(p,q): return all(a&b==b for a,b in zip(p,q))
    down={(x,p):sum(1<<ix[x,q] for q in S[x] if dom(p,q)) for x,p in states}
    @lru_cache(None)
    def compatible(x,l):
        return [ix[x,p] for p in S[x] if all((a|b).bit_count()>=3 for a,b in zip(p,l))]
    for t,x,l,y,r in rec:
        mask=down[y,r]
        for i in compatible(x,l): rows[t][i]|=mask
    trans=[[0]*N for _ in words]
    for t,row in enumerate(rows):
        for i,v in enumerate(row):
            while v:
                b=v&-v; v-=b; trans[t][b.bit_length()-1]|=1<<i
    def engine(M):
        @lru_cache(maxsize=24000)
        def byte(i,b):
            out=[0]*len(M)
            while b:
                v=b&-b; b-=v
                j=8*i+v.bit_length()-1
                for t,row in enumerate(M): out[t]|=row[j]
            return tuple(out)
        @lru_cache(maxsize=2500)
        def move(s):
            out=[0]*len(M)
            for i,b in enumerate(s.to_bytes((s.bit_length()+7)//8,'little')):
                if b: out=[a|v for a,v in zip(out,byte(i,b))]
            return tuple(out)
        return move
    f,b=engine(rows),engine(trans)
    mask=(1<<N)-1
    I,J=[sum(1<<i for i,(x,_) in enumerate(states) if x[0]==c) for c in (1,2)]
    def pack(a,b,c,e): return a|(b<<N)|(c<<(2*N))|(e<<(3*N))
    def unpack(s): return tuple((s>>(k*N))&mask for k in range(4))
    # Flag bits record a subset of {1,2} actually seen on the inner rim.
    # On a step into color c we may retain the flag or add c.
    def forward(s):
        return [pack(a,b|(a&I),c|(a&J),e|(b&J)|(c&I))
                for a,b,c,e in zip(*(f(v) for v in unpack(s)))]
    def backward(s):
        a,h,c,e=unpack(s)
        return [pack(*v) for v in zip(b(a|(h&I)|(c&J)),b(h|(e&J)),
                                       b(c|(e&I)),b(e))]
    def advance(sets,move):
        raw=sorted({v for s in sets for v in move(s)}, key=lambda s:(s.bit_count(),s))
        keep=[]
        for s in raw:
            if not any((p&s)==p for p in keep):
                keep.append(s)
                if len(keep)>2*cap: break
        if len(keep)<=cap: return keep
        keep=keep[:cap]
        for s in raw:
            if not any((p&s)==p for p in keep):
                choices=rng.sample(range(len(keep)),min(30,len(keep)))
                j=min(choices,key=lambda j:(keep[j]&~s).bit_count())
                keep[j]&=s
        # Every raw set includes a retained lower bound, even after merging.
        return list(set(keep))
    F=[[1<<ix[seam,init]]]
    finish=sum(1<<ix[seam,p] for p in S[seam] if dom(p,init))
    B=[[finish<<(3*N)]]
    good=set()
    for k in range(1,(max(targets)+1)//2+1):
        F.append(advance(F[-1],forward)); B.append(advance(B[-1],backward))
        for n in (2*k-1,2*k):
            if n in targets and all(a&b for a in F[n//2] for b in B[(n+1)//2]):
                good.add(n)
        print("full-palette seam",d,"depth",k,"lower-bound families",len(F[-1]),len(B[-1]),
              "certified lengths",sorted(good),"seconds",round(monotonic()-tic,2),flush=True)
    return good

def cyclic(d,n,seconds):
    # Independent exact cover of words by cyclic rim colorings, for gaps
    # too short to admit the prescribed seam.
    tic=monotonic()
    m=d*n; H=(d+1)*n
    def T(t,k): return 1+7*t+k
    def X(v,k): return 1+7*m+4*v+k
    def one(S,x):
        S.add_clause(x)
        for a,b in combinations(x,2): S.add_clause([-a,-b])
    cells=[]; inc=[[] for _ in range(H)]; fixed=[set() for _ in range(H+1)]
    def edge(v,w): fixed[v].add(w); fixed[w].add(v)
    for r,i in product(range(d+1),range(n)):
        v=r*n+i; j=(i+1)%n
        edge(v,r*n+j); edge(v,v-n if r else H)
        if r<d:
            q=(v,r*n+j,(r+1)*n+j,v+n)
            for h,u in enumerate(q): inc[u].append((len(cells),4+h%2,q[(h+2)%4]))
            cells.append(q)
    pairs=list(combinations(range(4),2))
    with Solver(name='g4') as A, Solver(name='g4') as F:
        for t in range(m):
            for S in (A,F):
                one(S,[T(t,k) for k in range(6)])
                S.add_clause([-T(t,6),T(t,4),T(t,5)])
                for k in (4,5): S.add_clause([-T(t,k),T(t,6)])
        for v in range(H+1): one(F,[X(v,c) for c in range(4)])
        F.add_clause([X(H,3)])
        for i in range(n):
            F.add_clause([-X(i,3)])
            for c in range(3): F.add_clause([-X(i,c),-X((i+1)%n,c)])
        for c in range(3): F.add_clause([X(i,c) for i in range(n)])
        for t,q in enumerate(cells):
            for cs in product(range(4),repeat=4):
                bad=[-X(v,c) for v,c in zip(q,cs)]
                for k in range(4):
                    if not legal(k,*cs): F.add_clause([-T(t,k)]+bad)
        aux=X(H,3)
        for v in range(H):
            for P in pairs:
                U=set(range(4))-set(P)
                cl=[X(u,c) for u in fixed[v] for c in U]
                for t,k,u in inc[v]:
                    cl.append(-T(t,6)); aux+=1
                    F.add_clause([-aux,T(t,k)])
                    F.add_clause([-aux]+[X(u,c) for c in U])
                    cl.append(aux)
                F.add_clause(cl)
        fresh=7*m
        @lru_cache(None)
        def term(xs):
            nonlocal fresh
            if len(xs)==1: return xs[0]
            fresh+=1
            for x in xs: A.add_clause([-fresh,x])
            return fresh
        def exclude(c):
            bad=set()
            for t,q in enumerate(cells):
                cs=tuple(c[v] for v in q)
                for k in range(4):
                    if not legal(k,*cs): bad.add(T(t,k))
            for v in range(H):
                base={c[u] for u in fixed[v]}
                for P in pairs:
                    if base.issubset(P):
                        bad.add(term(tuple(T(t,6 if c[u] in P else 9-k)
                                           for t,k,u in inc[v])))
            A.add_clause(sorted(bad))
        count=0
        while monotonic()-tic<seconds:
            if not A.solve():
                print("ALL CYCLIC WORDS",d,n,6**m,"witness orbits",count,
                      "seconds",round(monotonic()-tic,2),flush=True)
                return True
            model=set(A.get_model())
            w=[next(k for k in range(6) if T(t,k) in model) for t in range(m)]
            if not F.solve(assumptions=[T(t,k) for t,k in enumerate(w)]):
                print("joint coloring failed (not graph UNSAT)",d,n,w,flush=True)
                return False
            model=set(F.get_model())
            c=[next(k for k in range(4) if X(v,k) in model) for v in range(H+1)]
            assert set(c[:n])=={0,1,2}
            for v in range(H):
                if not any(w[t]<4 for t,_,_ in inc[v]):
                    assert len({c[u] for u in fixed[v]}|
                               {c[u] for t,k,u in inc[v] if w[t]==k})>=3
            assert all(legal(k,*(c[v] for v in q)) for k,q in zip(w,cells))
            for sign,shift in product((-1,1),range(n)):
                exclude([c[r*n+(shift+sign*i)%n] for r in range(d+1)
                         for i in range(n)]+[3])
            count+=1
        print("cyclic budget incomplete",d,n,count,flush=True)
        return False

check_five()
goal=set(range(8,16))
cert={d:seams(d,650,goal) for d in (1,2)}
for d in (1,2): cyclic(d,7,70)
for d in (1,2):
    if cert[d]!=goal:
        missing=goal-cert[d]
        cert[d]|=seams(d,2300,missing)
    print("full-palette concatenable lengths",d,sorted(cert[d]),flush=True)
```
