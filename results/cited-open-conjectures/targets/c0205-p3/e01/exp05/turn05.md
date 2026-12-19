```python
from itertools import combinations, permutations, product
from collections import Counter
from threading import Timer
from time import monotonic
from pysat.solvers import Solver

def ring(rows, I, O, match):
    n, m = len(rows), len(match)
    D = [row << (j*n) for j in range(m) for row in rows]
    for j in range(m):
        for u,v in zip(O,match[j]):
            D[j*n+u] |= 1 << (((j+1)%m)*n+v)
    return D

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def tr(A):
    B=[0]*len(A)
    for u,row in enumerate(A):
        for v in bits(row):
            B[v] |= 1<<u
    return B

def reach(A,u,live):
    seen=todo=1<<u
    while todo:
        b=todo&-todo
        add=A[b.bit_length()-1]&live&~seen
        todo=(todo^b)|add
        seen|=add
    return seen

def masks(n):
    return [(S, ((1<<n)-1)^sum(1<<v for v in S))
            for s in range(3) for S in combinations(range(n),s)]

def intact(D,tests):
    B=tr(D)
    for S,live in tests:
        u=(live&-live).bit_length()-1
        if reach(D,u,live)!=live or reach(B,u,live)!=live:
            return False
    return True

def certificates(D,tests):
    red,sep=[],[]
    for u,row in enumerate(D):
        for v in bits(row):
            D[u]^=1<<v
            S=next((S for S,live in tests if u not in S and v not in S
                    and not (reach(D,u,live)>>v)&1),None)
            D[u]^=1<<v
            if S is None:
                red.append((u,v))
            else:
                sep.append((u,v,S))
    return red,sep

# Test independent matchings on the two seams, hence no orbit assumption.
rows=[38,21,11,50,41,28]
I=(0,1,2)
O=(3,4,5)
tests=masks(12)
observed=Counter()
expected={(6*j+u,6*j+v) for j in range(2) for u,v in [(3,1),(4,0),(5,2)]}
for match in product(permutations(I),repeat=2):
    D=ring(rows,I,O,match)
    assert intact(D,tests)
    bad,sep=certificates(D,tests)
    assert set(bad)==expected
    for u,v in bad:
        D[u]^=1<<v
    assert intact(D,tests)
    joint=sum(x.bit_count()==y.bit_count()==3 for x,y in zip(D,tr(D)))
    assert not certificates(D,tests)[0]
    observed[len(bad),len(sep),joint]+=1
print("independent two-seam census (redundant,critical,joint after stripping):",
      dict(observed),"intact deletion tests per digraph",len(tests),flush=True)

# Search larger chambers with a compact exact cut witness: one partition
# (U,S,W) per forward tail or reverse head; only its selected heavy arc
# can cross U -> W, and |S| + |U intersect ports| <= 2.
#
# Strengthening: alternate the cell with its reverse, reflecting each seam
# to like-labelled ports. The local fans guarantee connectivity in this
# ring; a local witness still works because the neighboring ports are
# distinct. Every high exit now has a heavy seam arc, regardless of the
# entry types of the ORIGINAL cell. By Lemma 2.1 it cannot also witness an
# internal heavy arc forward: both head-side fragments would contain an
# untouched distant chamber. Reverse for high entries. Thus, writing a,b
# for the numbers of heavy exits/entries,
#   h_internal <= r+c-a-b.
# Seam heavy minus seam low-low averages a+b-3 over the alternating ring.
# Degree counting then gives q_internal+3p+3 <= min(r,c) unconditionally.
def build(n,t,cyclic):
    V=range(n)
    I=set(range(3))
    O=set(range(t))|set(range(3,6-t))
    perm=lambda u: 3*(u//3)+(u+1)%3 if cyclic else u
    assert not cyclic or (n%3==0 and t in (0,3))
    F=[]
    top=0
    def new():
        nonlocal top
        top+=1
        return top
    def eq(x,y):
        if x!=y:
            F.extend([[-x,y],[x,-y]])
    def and3(a,b,c):
        x=new()
        F.extend([[-x,a],[-x,b],[-x,c],[x,-a,-b,-c]])
        return x
    def amo(xs):
        F.extend([-x,-y] for x,y in combinations(xs,2))
    def unary(xs,m):
        # Exact prefix thresholds, also usable in positive polarity.
        prev=[]
        for x in xs:
            cur=[]
            for j in range(min(m,len(prev)+1)):
                y=new()
                old=prev[j] if j<len(prev) else None
                low=prev[j-1] if j else None
                if old is not None:
                    F.append([-old,y])
                F.append(([-low] if low is not None else [])+[-x,y])
                g=[-y]+([old] if old is not None else [])
                F.append(g+[x])
                if low is not None:
                    F.append(g+[low])
                cur.append(y)
            prev=cur
        return prev
    E={(u,v):new() for u in V for v in V if u!=v}
    r=[new() for _ in V]
    c=[new() for _ in V]
    for u in V:
        F.append([r[u],c[u]])
        eq(r[u],r[perm(u)])
        eq(c[u],c[perm(u)])
        if cyclic and u%3:
            continue
        for X,d,h in (([E[u,v] for v in V if v!=u],3-int(u in O),r[u]),
                      ([E[v,u] for v in V if v!=u],3-int(u in I),c[u])):
            z=unary(X,d+1)
            F.append([z[d-1]])
            eq(h,z[d])
    H={e:and3(x,r[e[0]],c[e[1]]) for e,x in E.items()}
    Q=[and3(x,-r[u],-c[v]) for (u,v),x in E.items()]
    P=[]
    for a,b in zip(r,c):
        w=new()
        F.extend([[-w,a],[-w,b],[-a,-b,w]])
        P.append(w)
    pm=(n-6)//5
    qm=(n-6)//2
    ph=unary(P,pm+1)
    qh=unary(Q,qm+1)
    F.extend([[-ph[pm]],[-qh[qm]]])
    high=[unary(xs,n) for xs in (r,c)]
    port=[unary([r[u] for u in sorted(O)],3),
          unary([c[u] for u in sorted(I)],3)]
    for p,q in product(range(pm+1),range(qm+1)):
        lo=([-ph[p-1]] if p else [])+([-qh[q-1]] if q else [])
        d=q+3*p+3
        for z in high:
            F.append(lo+([z[d-1]] if d<=n else []))
        # To escape C\R or reach R\C with P blocked requires q+p >=
        # the number of high exits or high entries, respectively.
        if p+q<3:
            for z in port:
                F.append([ph[p],qh[q],-z[p+q]])

    fw={e:new() for e in E}
    bw={e:new() for e in E}
    groups=n//3 if cyclic else n
    group=lambda u: u//3 if cyclic else u
    # Slot arrows orient a forest, so a topological ordering exists.
    # A finite rotation-invariant acyclic orientation has acyclic quotient.
    rank={(i,j):new() for i,j in combinations(range(2*groups),2)}
    def before(i,j):
        return rank[i,j] if i<j else -rank[j,i]
    for i,j,k in combinations(range(2*groups),3):
        F.extend([[-rank[i,j],-rank[j,k],rank[i,k]],
                  [rank[i,j],rank[j,k],-rank[i,k]]])
    for (u,v),a in E.items():
        e=u,v
        e2=perm(u),perm(v)
        eq(a,E[e2])
        eq(fw[e],fw[e2])
        eq(bw[e],bw[e2])
        f,b,h=fw[e],bw[e],H[e]
        F.extend([[-h,f,b],[-f,h],[-b,h],
                  [-b,before(group(u),groups+group(v))],
                  [-f,before(groups+group(v),group(u))]])
    for reverse,ports,flags in ((False,O,fw),(True,I,bw)):
        arc=lambda u,v: (v,u) if reverse else (u,v)
        for u in V:
            if cyclic and u%3:
                continue
            fs={v:flags[arc(u,v)] for v in V if v!=u}
            if u in ports:
                F.extend([-f] for f in fs.values())
                continue
            amo(fs.values())
            U=[new() for _ in V]
            S=[new() for _ in V]
            W=[new() for _ in V]
            for i in V:
                F.append([U[i],S[i],W[i]])
                amo((U[i],S[i],W[i]))
            cost=S+[U[i] for i in sorted(ports)]
            F.append([-unary(cost,3)[2]])
            for v,f in fs.items():
                F.extend([[-f,U[u]],[-f,W[v]]])
            for i,j in E:
                F.append([-U[i],-W[j],-E[arc(i,j)]]+([fs[j]] if i==u else []))
    # Seed the most common violated intact fan cuts; others are separated
    # exactly on SAT models, without materializing exponentially many cuts.
    for reverse,ports in ((False,O),(True,I)):
        for size in (2,3):
            for U in combinations(V,size):
                if cyclic and min(U)%3:
                    continue
                rem=set(V)-set(U)
                budget=2-len(ports.intersection(U))
                if budget<0:
                    continue
                for S in combinations(sorted(rem),budget):
                    W=rem-set(S)
                    F.append([E[j,i] if reverse else E[i,j] for i in U for j in W])

    def lex(X,Y):
        prefix=[]
        for x,y in zip(X,Y):
            if x==y:
                continue
            F.append(prefix+[-x,y])
            g=new()
            F.extend([prefix+[x,y,g],prefix+[-x,-y,g]])
            prefix=[-g]
    vec=r+c+list(E.values())
    def sym(p,rev):
        lex(vec,([c[p[u]] for u in V]+[r[p[u]] for u in V] if rev else
                 [r[p[u]] for u in V]+[c[p[u]] for u in V])+
            [E[p[v],p[u]] if rev else E[p[u],p[v]] for u,v in E])
    step=3 if cyclic else 1
    for a,b in combinations(range(0,n,step),2):
        if (a in I,a in O)!=(b in I,b in O):
            continue
        p=list(V)
        for i in range(step):
            p[a+i],p[b+i]=b+i,a+i
        sym(p,False)
    p=list(V)
    for a,b in zip(sorted(I-O),sorted(O-I)):
        p[a],p[b]=b,a
    sym(p,True)
    return I,O,E,F

def missed(rows,I,O,E):
    n=len(rows)
    full=(1<<n)-1
    tests=masks(n)
    for reverse,A,ports in ((False,rows,O),(True,tr(rows),I)):
        gates=sum(1<<i for i in ports)
        for S,live in tests:
            for u in bits(live):
                U=reach(A,u,live)
                if (U&gates).bit_count()+len(S)<3:
                    return [E[y,x] if reverse else E[x,y]
                            for x in bits(U) for y in bits(live&~U)]
    return None

deadline=monotonic()+248
jobs=([(n,t,True,6) for n in (12,15,18) for t in (0,3)]
      +[(10,t,False,35) for t in (3,0,1,2)]
      +[(21,t,True,10) for t in (0,3)]
      +[(11,t,False,10) for t in (3,0,1,2)])
for n,t,cyc,limit in jobs:
    if monotonic()>deadline-3:
        break
    I,O,E,F=build(n,t,cyc)
    with Solver(name='g4',bootstrap_with=F) as s:
        tm=Timer(max(.1,min(limit,deadline-monotonic())),s.interrupt)
        tm.daemon=True
        tm.start()
        start=monotonic()
        extra=0
        try:
            while True:
                ans=s.solve_limited(expect_interrupt=True)
                if ans is not True:
                    break
                m=set(s.get_model())
                rows=[sum(1<<v for v in range(n) if v!=u and E[u,v] in m)
                      for u in range(n)]
                cut=missed(rows,I,O,E)
                if cut is None:
                    break
                s.add_clause(cut)
                extra+=1
        finally:
            tm.cancel()
            tm.join()
        print("order",n,"overlap",t,"threefold symmetry required",cyc,
              "zero-redundancy SAT",ans,"extra cuts",extra,
              "seconds",round(monotonic()-start,2),flush=True)
        if ans:
            print("cell rows",rows,"entries",sorted(I),"exits",sorted(O),flush=True)
            for copies in (2,3):
                D=ring(rows,sorted(I),sorted(O),[sorted(I)]*copies)
                tests=masks(len(D))
                assert intact(D,tests)
                deg=[(x.bit_count(),y.bit_count()) for x,y in zip(tr(D),D)]
                assert all(min(d)>=3 and d!=(3,3) for d in deg)
                red,sep=certificates(D,tests)
                print("DIRECT",copies,"degrees",deg[:n],"cuts",len(tests),
                      "redundant",red,"representative separators",
                      [a for a in sep if a[0]<n],flush=True)
                assert not red
            break
```
