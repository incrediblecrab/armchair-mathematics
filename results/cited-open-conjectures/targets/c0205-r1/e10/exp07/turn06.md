```python
import itertools as it
import hashlib, threading
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Can even ONE of the two square components have all nine of its
# nonmatching edges marked? Leave the other component's contraction
# unspecified. Do not impose a perfect matching or minimality elsewhere.
n = 18
attach = [(0,2),(2,2),(2,3),(3,0),(3,4),(4,4)]
square = list(it.product(range(2),repeat=2))
H = sorted((o+i,o+j) for o in (8,13) for i,j in square+attach)
fixed = set(H) | {(0,0),(1,1)}
mix = [(i,j) for i in range(n) for j in range(n) if (i<8)!=(j<8)]

def run(removed):
    p = IDPool()
    f = []
    def card(v,lo,hi):
        assert 0<=lo<=hi<=len(v)
        if lo:
            f.extend(CardEnc.atleast(v,lo,vpool=p,encoding=EncType.seqcounter).clauses)
        if hi<len(v):
            f.extend(CardEnc.atmost(v,hi,vpool=p,encoding=EncType.seqcounter).clauses)
    def disj(v):
        a=p.id()
        f.append([-a,*v])
        f.extend([a,-x] for x in v)
        return a
    def conj(x,y):
        a=p.id()
        f.extend(([-a,x],[-a,y],[a,-x,-y]))
        return a
    x={e:p.id() for e in mix}
    for side in (0,1):
        for v in range(n):
            d=(4 if v<8 else 5)-sum(e[side]==v for e in fixed)
            card([x[e] for e in mix if e[side]==v],d,d)
        # Sort the six interchangeable ordinary lows by their high neighbors.
        for i in range(2,7):
            prefix=[]
            for j in range(8,18):
                a,b=(x[i,j],x[i+1,j]) if side==0 else (x[j,i],x[j,i+1])
                f.append([*prefix,-a,b])
                g=p.id()
                f.extend(([g,*prefix,a,b],[g,*prefix,-a,-b]))
                prefix=[-g]
    for side in (0,1):
        for u in range(1,256):
            if (u>>2).bit_count()<5:
                continue
            lows=[i for i in range(8) if u>>i&1]
            v=[disj([x[i,j] if side==0 else x[j,i] for i in lows])
               for j in range(8,n)]
            card(v,len(lows)+3-(u&3).bit_count(),len(v))

    tree=[e for e in H if e[0]<13 and e!=removed]
    adj={}
    for i,j in tree:
        adj.setdefault(i,[]).append(n+j)
        adj.setdefault(n+j,[]).append(i)
    leaves={a for a in adj if len(adj[a])==1}
    extra=4-len(leaves)
    w={}
    for i,j in tree:
        U=[p.id() for a in range(n)]
        T=[p.id() for a in range(n)]
        w[i,j]=(U,T)
        f.extend(([U[i]],[T[j]]))
        # At a shared column, two private-neighbor witnesses have disjoint
        # U's: their union avoids the other three neighbors of the column,
        # so expansion applies to the union and to any nonempty intersection.
        # The column itself lies in both neighborhoods but not in that of
        # the intersection. Transpose for a shared row.
        sub={i}
        for z in range(9):
            sub|={b for a in sub for b in adj[a] if {a,b}!={i,n+j}}
        # There are 13 nonneighbors per high vertex. The charges |T|-1,
        # |U|-1 total 14 per edge. A leaf must leave a nonneighbor unused:
        # otherwise its opposite witness side has two vertices. The other
        # row (or column) then has degree 4 and uses all four nonfocal
        # neighbors. Its high mate gives a second nonmatched high edge.
        hi=15-len(sub)-len(sub&leaves)
        card(T,hi-extra,hi)
        card(U,16-hi,16-hi+extra)
        card(U+T,16,16)
        for a,b in sorted(fixed-{(i,j)}):
            f.append([-U[a],-T[b]])
        for (a,b),z in x.items():
            f.append([-U[a],-T[b],-z])
        ul,tl=disj(U[:8]),disj(T[:8])
        # If both low subsets are nonempty, adding their expansion
        # inequalities forces both low-low edges to be accounted for and
        # all highs outside the opposite witness to be reached by lows.
        for a in (0,1):
            f.append([-ul,-tl,U[a],T[a]])
        for side,(A,B,c) in enumerate(((U,T,i),(T,U,j))):
            for b in range(n):
                bylow=[]
                anyrow=[]
                for a in range(n):
                    if a==c:
                        continue
                    e=(a,b) if side==0 else (b,a)
                    if e in fixed:
                        z=A[a]
                    elif e in x:
                        z=conj(A[a],x[e])
                    else:
                        continue
                    anyrow.append(z)
                    if a<8:
                        bylow.append(z)
                # By expansion, the nonempty set A-{c} reaches all of ~B.
                f.append([B[b],*anyrow])
                if b>=8:
                    f.append([-ul,-tl,B[b],*bylow])
    gaps=[]
    for a in sorted(adj):
        row=a<n
        v=a if row else a-n
        ws=[t[1 if row else 0] for e,t in w.items() if e[0 if row else 1]==v]
        local=[]
        for b in range(n):
            y=[s[b] for s in ws]
            f.extend([-z,-zz] for z,zz in it.combinations(y,2))
            e=(v,b) if row else (b,v)
            if e in fixed:
                continue
            g=p.id()
            y+=([x[e]] if e in x else [])
            f.append([g,*y])
            f.extend([-g,-z] for z in y)
            local.append(g)
        if a in leaves:
            f.append(local)
        gaps+=local
    card(gaps,4,4)

    h=hashlib.sha256()
    for c in f:
        h.update((' '.join(map(str,c))+' 0\n').encode())
    with Solver(name='g4',bootstrap_with=f,with_proof=True) as s:
        timer=threading.Timer(48,s.interrupt)
        timer.start()
        try:
            ans=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("single-tree relaxation",removed,"leaves",len(leaves),
              "vars/clauses",p.top,len(f),"status",ans,"sha256",h.hexdigest(),flush=True)
        if ans is False:
            count=0
            with Solver(name='g3',bootstrap_with=f) as ck:
                for line in it.chain(s.get_proof() or [],('0',)):
                    if line.startswith('d '):
                        continue
                    c=list(map(int,line.split()))[:-1]
                    assert not ck.propagate(assumptions=[-z for z in c])[0]
                    ck.add_clause(c)
                    count+=1
            print("RUP verified",count,flush=True)
        elif ans:
            m=set(s.get_model())
            print("relaxation B", [sum(1<<j for j in range(n)
                  if (i,j) in fixed or x.get((i,j),0) in m) for i in range(n)],flush=True)
for i,j in square:
    run((8+i,8+j))
```
