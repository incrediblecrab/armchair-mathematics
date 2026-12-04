```python
import os, tempfile, hashlib
from time import monotonic

source = r'''
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import lcm
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

def cyc(a,b,c):
    return min((a,b,c),(b,c,a),(c,a,b))

tetra = tuple(sorted(cyc(*f) for f in [(0,1,2),(0,3,1),(0,2,3),(1,3,2)]))

def rotations(F):
    n = len(F)//2 + 2
    succ = [{} for _ in range(n)]
    for a,b,c in F:
        succ[a][b]=c
        succ[b][c]=a
        succ[c][a]=b
    R = []
    for s in succ:
        a=min(s)
        row=[a]
        while s[row[-1]] != a:
            row.append(s[row[-1]])
        assert len(row)==len(s)
        R.append(tuple(row))
    return R

def canonical(R, maps=False):
    n=len(R)
    inv=[(len(row),tuple(sorted(len(R[v]) for v in row))) for row in R]
    first=min(inv)
    starts=[(a,b) for a in range(n) if inv[a]==first for b in R[a]]
    second=min(inv[b] for a,b in starts)
    best=None
    for a,b in starts:
        if inv[b]!=second:
            continue
        for sign in (1,-1):
            order=[a]
            parent={a:b}
            labels={a:0}
            code=bytearray()
            for v in order:
                row=R[v]
                k=row.index(parent[v])
                code.append(len(row))
                for i in range(len(row)):
                    w=row[(k+sign*i)%len(row)]
                    if w not in labels:
                        labels[w]=len(order)
                        order.append(w)
                        parent[w]=v
                    code.append(labels[w])
            if best is None or code<best:
                best=code
                winners=[order]
            elif maps and code==best:
                winners.append(order)
    return winners if maps else bytes(best)

def grow(parents):
    out={}
    for F in parents:
        R=rotations(F)
        n=len(R)
        for v,row in enumerate(R):
            r=row+row
            for i in range(len(row)):
                for p in range(1,min(3,len(row)-1)+1):
                    # The new degree-(p+2) vertex can be chosen minimum:
                    # a vertex of minimum degree <=5 has a contractible
                    # incident edge (the chords of its link have an ear).
                    if len(row)-p+2 < p+2:
                        continue
                    a,b=r[i],r[i+p]
                    if any(len(R[w])+(w in (a,b))<p+2
                           for w in range(n) if w!=v):
                        continue
                    old={cyc(v,r[j],r[j+1]) for j in range(i,i+p)}
                    new={cyc(n,r[j],r[j+1]) for j in range(i,i+p)}
                    H=tuple(sorted((set(F)-old)|new|{cyc(v,a,n),cyc(v,n,b)}))
                    key=canonical(rotations(H))
                    if key not in out:
                        out[key]=H
    return [out[k] for k in sorted(out)]

def placements(F,d):
    R=rotations(F)
    n=len(R)
    E=sorted((v,w) for v,row in enumerate(R) for w in row if v<w)
    ei={e:i for i,e in enumerate(E)}
    inds=[[ei[tuple(sorted((v,w)))] for w in row] for v,row in enumerate(R)]
    orders=canonical(R,True)
    perms=[]
    for o in orders[1:]:
        g=dict(zip(orders[0],o))
        perms.append(tuple(ei[tuple(sorted((g[v],g[w])))] for v,w in E))

    # Each dual vertex is a primal face. At most two subdivisions are
    # possible except on a triangular face with all three edges split once.
    # Two singles must be on consecutive edges; a double occupies one edge.
    patterns=[]
    sums=[]
    masks=[]
    for row in R:
        k=len(row)
        z=(0,)*k
        P=set() if k==3 else {z}
        for i in range(k):
            for m in (1,2):
                t=list(z); t[i]=m; P.add(tuple(t))
            t=list(z); t[i]=t[(i+1)%k]=1; P.add(tuple(t))
        if k==3:
            P.add((1,1,1))
        P=sorted(P,key=lambda t:(sum(t),t))
        patterns.append(P)
        sums.append([sum(t) for t in P])
        masks.append([[sum(1<<j for j,t in enumerate(P) if t[i]==m)
                       for m in range(3)] for i in range(k)])
    reverse=[[R[w].index(v) for w in R[v]] for v in range(n)]
    pick=[-1]*n
    def visit(todo,D,total):
        lo=hi=total
        for v in todo:
            b=D[v]
            lo+=sums[v][(b&-b).bit_length()-1]
            hi+=sums[v][b.bit_length()-1]
        if not lo<=2*d<=hi:
            return
        if not todo:
            q=[-1]*len(E)
            for v,row in enumerate(R):
                for i,h in enumerate(inds[v]):
                    m=patterns[v][pick[v]][i]
                    assert q[h] in (-1,m)
                    q[h]=m
            q=tuple(q)
            if all(q<=tuple(q[i] for i in perm) for perm in perms):
                yield E,q
            return
        v=min(todo,key=lambda v:(D[v].bit_count(),v))
        rest=todo-{v}
        b=D[v]
        while b:
            bit=b&-b; b-=bit
            j=bit.bit_length()-1
            D1=D.copy()
            for i,w in enumerate(R[v]):
                if w in rest:
                    D1[w]&=masks[w][reverse[v][i]][patterns[v][j][i]]
                    if not D1[w]:
                        break
            else:
                pick[v]=j
                yield from visit(rest,D1,total+sums[v][j])
    yield from visit(set(range(n)),[(1<<len(p))-1 for p in patterns],0)

def graph(F,E,q):
    faces={e:[] for e in E}
    for i,(a,b,c) in enumerate(F):
        for v,w in ((a,b),(b,c),(c,a)):
            faces[tuple(sorted((v,w)))].append(i)
    adj=[0]*27
    j=len(F)
    for e,m in zip(E,q):
        a,b=faces[e]
        path=[a,*range(j,j+m),b]
        j+=m
        for v,w in zip(path,path[1:]):
            adj[v]|=1<<w
            adj[w]|=1<<v
    assert j==27 and all(not (adj[v]&adj[w]) for v in range(j) for w in bits(adj[v]))
    return adj

def bits(m):
    while m:
        b=m&-m; m-=b
        yield b.bit_length()-1

FULL=(1<<27)-1
def maximal(adj,P):
    co=[P&~(a|1<<v) for v,a in enumerate(adj)]
    def rec(s,p,x):
        if not p:
            if not x:
                yield s
            return
        a=max(bits(p|x),key=lambda v:(p&co[v]).bit_count())
        for v in bits(p&~co[a]):
            b=1<<v
            yield from rec(s|b,p&co[v],x&co[v])
            p^=b; x|=b
    yield from rec(0,P,0)

def integers(x):
    vals=[Fraction(float(v)).limit_denominator(10**6) for v in x]
    den=lcm(*(v.denominator for v in vals))
    return den,[v.numerator*(den//v.denominator) for v in vals]

def separator(adj):
    sets=np.array(list(maximal(adj,FULL)),dtype=np.int64)
    D=(sets[:,None]>>np.arange(27))&1
    s=linprog(-np.ones(27),A_ub=D,b_ub=np.ones(len(sets)),method='highs-ds')
    assert s.success,s.message
    _,w=integers(s.x)
    assert min(w)>=0
    def mw(P):
        if not P:
            return 0
        b=P&-P; v=b.bit_length()-1
        return max(mw(P^b),w[v]+mw(P&~(b|adj[v])))
    M=mw(FULL)
    assert 8*M<3*sum(w),(w,M)
    print("STRICT",[(v,z) for v in range(27) for z in bits(adj[v]) if v<z],
          w,M,sum(w),flush=True)
    raise SystemExit

def exact_lp(adj,C,extras):
    U,V=extras or (0,0)
    cols=np.array(sorted({s for z in {0,U,V,U|V} for s in maximal(adj,C&~z)}),
                  dtype=np.int64)
    D=(cols[None,:]>>np.array(list(bits(C)))[:,None])&1
    if extras:
        A,B=(cols&U)==0,(cols&V)==0
        D=np.vstack((D,A,B))
        J=(A&B).astype(np.int8)
    else:
        J=np.zeros(len(cols),dtype=np.int8)
    s=linprog(-J,A_ub=-D,b_ub=np.full(len(D),-3/8),
              A_eq=np.ones((1,len(cols))),b_eq=[1],method='highs-ds')
    if s.status==2:
        separator(adj)
    assert s.success,s.message
    pos=np.flatnonzero(s.x>0)
    T,h=integers(s.x[pos])
    mass=D[:,pos].astype(object)@np.array(h,dtype=object)
    assert sum(h)==T and min(h)>=0 and min(mass)*8>=3*T
    lower=Fraction(sum(int(J[i])*m for i,m in zip(pos,h)),T)
    den,y=integers(-s.ineqlin.marginals)
    assert min(y)>=0
    upper=Fraction(8*max(den*J.astype(object)+np.array(y,dtype=object)@D)
                   -3*sum(y),8*den)
    assert lower==upper,(lower,upper)
    return lower,("LP",T,[(hex(int(cols[i])),m) for i,m in zip(pos,h)],den,y)

ATLEAST=[[[8*v+j+1 for j in c] for c in combinations(range(8),6)] for v in range(27)]
def trial(adj):
    X=[v for v,a in enumerate(adj) if a.bit_count()==2]
    def data(x):
        u,v=bits(adj[x])
        U,V=adj[u]&~(1<<x),adj[v]&~(1<<x)
        return u,v,U,V
    x=next((x for x in X if data(x)[2]&data(x)[3]),X[0])
    u,v,U,V=data(x)
    copy=U&V
    H=FULL^(1<<x)
    C=H^adj[x]
    S=U|V
    edge=next(((a,b) for a in bits(S) for b in bits(adj[a]&S)),None)
    path=next(((a,b) for a,b in combinations(bits(S),2)
               if any(adj[c]&adj[b]&C for c in bits(adj[a]&C) if c!=b)),None)
    # A length-three path between distinct marked vertices bounds their
    # overlap by 1/4, because its interior vertices are adjacent.
    k=0 if copy else 2 if edge else 4 if path else 5
    with Solver(name='g3') as sol:
        for i in bits(H):
            for c in ATLEAST[i]:
                sol.add_clause(c)
            for j in bits(adj[i]&H):
                if i<j:
                    for t in range(8):
                        sol.add_clause([-(8*i+t+1),-(8*j+t+1)])
        if not copy:
            for i in bits(S):
                for j in range(8-k,8):
                    sol.add_clause([-(8*i+j+1)])
        anchor=(edge[0] if edge else next(bits(S)))
        for j in range(8):
            sol.add_clause([(1 if j<3 else -1)*(8*anchor+j+1)])
        sol.conf_budget(1800)
        if sol.solve_limited():
            model=set(sol.get_model())
            pal=[0]*27
            for i in bits(H):
                colors=[j for j in range(8) if 8*i+j+1 in model]
                assert len(colors)>=3
                pal[i]=sum(1<<j for j in colors[:3])
            if copy:
                pal[x]=pal[next(bits(copy))]
            assert all(not(pal[i]&pal[j]) for i in range(27) for j in bits(adj[i]))
            if copy:
                return "copy",("SAT",x,tuple(pal))
            def avail(Z):
                m=255
                for i in bits(Z):
                    m&=~pal[i]
                return m
            A,B=avail(U),avail(V)
            assert min(A.bit_count(),B.bit_count())>=3 and (A&B).bit_count()==k
            return str(Fraction(k,8)),("SAT",x,tuple(pal))
    if copy:
        _,cert=exact_lp(adj,H,None)
        return "copy",("copy",x,cert)
    p,cert=exact_lp(adj,C,(U,V))
    if 8*p<1:
        separator(adj)
    return str(p),(x,cert)
'''

fd, filename = tempfile.mkstemp(prefix="ht27_",suffix=".py",dir=".")
with os.fdopen(fd,"w") as f:
    f.write(source)
print("Generator/test module:",os.path.basename(filename),
      hashlib.sha256(source.encode()).hexdigest(),flush=True)
exec(compile(source,filename,"exec"))
start=monotonic()
level=[tetra]
for n in range(5,12):
    level=grow(level)
    expected={5:1,6:2,7:5,8:14,9:50,10:233,11:1249}[n]
    assert len(level)==expected,(n,len(level))
    if n<9:
        continue
    d=31-2*n
    hist=Counter()
    methods=Counter()
    example=None
    finished=0
    for ki,F in enumerate(level):
        stopped=False
        for E,q in placements(F,d):
            if monotonic()-start>252:
                stopped=True
                break
            adj=graph(F,E,q)
            opt,cert=trial(adj)
            hist[opt]+=1
            methods["copy" if opt=="copy" else "SAT" if cert[0]=="SAT" else "LP"]+=1
            if opt!="copy" and (example is None or Fraction(opt)<Fraction(example[0])):
                example=(opt,ki,F,[(e,m) for e,m in zip(E,q) if m],cert)
        if stopped:
            break
        finished+=1
    print("d",d,"triangulations finished",finished,"of",len(level),
          "including partial next kernel" if finished<len(level) else "complete",
          "counts",dict(hist),"methods",dict(methods),
          "elapsed",round(monotonic()-start,1),flush=True)
    print("Least non-copy optimum witness (opt,kernel_index,oriented_dual_faces,"
          "nonzero_dual_edge_labels,certificate):",example,flush=True)
    if finished<len(level) or monotonic()-start>235:
        break
```
