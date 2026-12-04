```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

t0=monotonic()
V=range(50)
F=(1<<50)-1
def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m^=z
def tr(v,a,b):
    return 25*(v//25)+5*((v//5+a)%5)+(v+b)%5
def add(g,u,v):
    g[u]|=1<<v
    g[v]|=1<<u
H=[0]*50
for x in range(5):
    for y in range(5):
        u=5*x+y
        add(H,u,tr(u,0,1))
        add(H,u+25,tr(u+25,0,2))
        for t in range(5):
            add(H,u,25+5*t+(y+(t-x)**2)%5)
E=[[0]*50 for _ in V]
orb=[()]
for u,v in combinations(V,2):
    if H[u]>>v&1 or E[u][v]:
        continue
    o=[(tr(u,a,b),tr(v,a,b)) for a in range(5) for b in range(5)]
    for w,z in o:
        assert not E[w][z]
        E[w][z]=E[z][w]=len(orb)
    orb.append(o)
assert len(orb)==43
perms=[]
for a in (1,2,3,4):
    for b in range(5):
        p=[]
        for v in V:
            s=v//25
            x,y=v//5%5,v%5
            p.append(25*s+5*((a*x+b*s)%5)+(a*a*y+2*a*b*x+b*b*s)%5)
        q=[0]*43
        for u,v in combinations(V,2):
            l,k=E[u][v],E[p[u]][p[v]]
            assert bool(l)==bool(k) and q[l] in (0,k)
            q[l]=k
        assert sorted(q)==list(range(43))
        perms.append(q)
s=Solver(name="cadical195")
aux=42
def var():
    global aux
    aux+=1
    return aux
for q in perms:
    eq=None
    for i in range(1,43):
        j=q[i]
        if i==j:
            continue
        front=[] if eq is None else [-eq]
        s.add_clause(front+[-i,j])
        z=var()
        s.add_clause(front+[i,j,z])
        s.add_clause(front+[-i,-j,z])
        eq=z

# Exact nondomination for every four-set, modulo all 25 translations.
# Only forward Tseitin implications are needed for existential escape terms.
terms={}
def term(ls):
    k=tuple(sorted(set(ls)))
    assert k and not set(k).intersection(-u for u in k)
    if len(k)==1:
        return k[0]
    if k not in terms:
        z=terms[k]=var()
        for u in k:
            s.add_clause([-z,u])
    return terms[k]
def transmask(ds,a,b):
    return sum(1<<tr(v,a,b) for v in ds)
seen=set()
nrows=0
for root in (0,25):
    for others in combinations([v for v in V if v!=root],3):
        ds=(root,)+others
        m=sum(1<<v for v in ds)
        if m in seen:
            continue
        seen.update(transmask(ds,a,b) for a in range(5) for b in range(5))
        escapes=set()
        for w in V:
            es={E[v][w] for v in ds}
            if 0 not in es:
                escapes.add(term(-l for l in es))
        s.add_clause(sorted(escapes))
        nrows+=1
assert len(seen)==230300 and nrows==9212
del seen
print("exact W0:",nrows,"four-set orbits;",len(terms),"escape conjunctions",flush=True)

ij=list(combinations(range(7),2))
def pc(p):
    return tuple(sorted({(-1 if j==i+1 else 1)*E[p[i]][p[j]]
                         for i,j in ij if E[p[i]][p[j]]}))
def paths(g,S,roots,cap):
    out=set()
    def ext(v,allowed,p):
        if len(p)==7:
            yield pc(p)
        else:
            nxt=allowed&~(g[v]|1<<v)
            for w in bits(g[v]&allowed):
                yield from ext(w,nxt,p+(w,))
    for r in roots:
        ct=0
        for c in ext(r,S,(r,)):
            if c not in out:
                out.add(c)
                ct+=1
                if ct==cap:
                    break
    return out
learned=set()
def learn(cs,rotate=False):
    for c in cs:
        if c in learned:
            continue
        cc=[tuple(sorted(q[l] if l>0 else -q[-l] for l in c)) for q in perms] if rotate else [c]
        for k in cc:
            if k not in learned:
                learned.add(k)
                s.add_clause(k)
learn(paths(H,F,(0,25),None))
nbase=len(learned)

# Completely classify the 7-path obstructions on the union of any two
# parallel affine lines, including a line from each side. Small supports
# give short clauses that are expensive to discover from whole graphs.
linegraphs=0
for ax,by in [(0,1)]+[(1,b) for b in range(5)]:
    lines={}
    for side in (0,25):
        lines[side]=sorted({tuple(sorted(tr(v,k*ax,k*by) for k in range(5)))
                            for v in range(side,side+25)})
    for side in (0,25):
        A=lines[side][0]
        for side2 in (0,25):
            if side2<side:
                continue
            for B in lines[side2]:
                if A==B:
                    continue
                vertices=A+B
                S=sum(1<<v for v in vertices)
                roots=(A[0],B[0])
                ids=sorted({E[u][v] for u,v in combinations(vertices,2)}-{0})
                loc={l:i for i,l in enumerate(ids)}
                edges=[(u,v,loc[E[u][v]]) for u,v in combinations(vertices,2) if E[u][v]]
                live=set(range(1<<len(ids)))
                while live:
                    m=min(live)
                    g=[h&S for h in H]
                    for u,v,i in edges:
                        if m>>i&1:
                            add(g,u,v)
                    cs=paths(g,S,roots,1)
                    linegraphs+=1
                    if not cs:
                        live.remove(m)
                    else:
                        learn(cs,True)
                        for c in cs:
                            pos=sum(1<<loc[l] for l in c if l>0)
                            neg=sum(1<<loc[-l] for l in c if l<0)
                            live={t for t in live if t&pos or t&neg!=neg}
nline=len(learned)-nbase

# Also rule out every non-P7-free internal Cayley graph on either 25-set.
sidecounts=[]
for root in (0,25):
    S=((1<<25)-1)<<root
    ids=sorted({E[root][v] for v in bits(S)}-{0})
    assert len(ids)==11
    good=0
    for m in range(2048):
        g=[h&S for h in H]
        for i in bits(m):
            for u,v in orb[ids[i]]:
                add(g,u,v)
        cs=paths(g,S,(root,),1)
        if cs:
            learn(cs,True)
        else:
            good+=1
    sidecounts.append(good)
print("base clauses",nbase,"two-line models",linegraphs,"extra two-line clauses",nline,
      "path-free 25-vertex side masks",sidecounts,"total path clauses",len(learned),
      "setup seconds",round(monotonic()-t0,2),flush=True)

alive={}
for c in (0,25):
    for r in V:
        if E[c][r]:
            z=alive[c,r]=var()
            s.add_clause([-z,-E[c][r]])
    s.add_clause([z for (u,r),z in alive.items() if u==c])
def cover(cl,target,avail):
    a=sorted(((cl[d]&target,d) for d in bits(avail)),key=lambda t:-t[0].bit_count())
    best=[]
    for m,d in a:
        if m and not any(m&~u==0 for u,_ in best):
            best.append((m,d))
    by={w:[t for t in best if t[0]>>w&1] for w in bits(target)}
    def go(t,n):
        if not t:
            return ()
        if not n:
            return
        w=min(bits(t),key=lambda w:len(by[w]))
        for m,d in by[w]:
            z=go(t&~m,n-1)
            if z is not None:
                return (d,)+z
    return go(target,4)
def trap(c,r,ds):
    front={-alive[c,r]}|{-E[c][u] for u in ds if E[c][u]}
    for w in V:
        es={E[u][w] for u in ds}
        if 0 in es or E[r][w] in es:
            continue
        cond={-e for e in es}
        if E[r][w]:
            cond.add(E[r][w])
        front.add(term(cond))
    s.add_clause(sorted(front))

stats=Counter()
deeper=[]
status="time budget"
while monotonic()-t0<244:
    s.conf_budget(3500)
    ans=s.solve_limited()
    if ans is None:
        stats["solver restarts on budget"]+=1
        continue
    if not ans:
        status="exhausted modulo explicitly listed deeper cases"
        break
    M=set(s.get_model())
    m=sum(1<<(e-1) for e in range(1,43) if e in M)
    g=H.copy()
    for i in bits(m):
        for u,v in orb[i+1]:
            add(g,u,v)
    cs=paths(g,F,(0,25),5)
    if cs:
        learn(cs,True)
        stats["mixed path models"]+=1
        continue
    cl=[h|1<<v for v,h in enumerate(g)]
    n=0
    for (c,r),z in alive.items():
        if z in M:
            ds=cover(cl,cl[r],cl[c])
            if ds is not None:
                trap(c,r,ds)
                n+=1
    if n:
        stats["path-free with W1 cuts"]+=1
        stats["individual trap cuts"]+=n
    else:
        deeper.append(hex(m))
        print("DEEPER",hex(m),flush=True)
        s.add_clause([-e if e in M else e for e in range(1,43)])
        if len(deeper)>=10:
            status="deeper batch ready"
            break
print("42-bit exact nondomination search:",status,dict(stats),"path clauses",len(learned),
      "deeper masks",deeper,"seconds",round(monotonic()-t0,2))
```
