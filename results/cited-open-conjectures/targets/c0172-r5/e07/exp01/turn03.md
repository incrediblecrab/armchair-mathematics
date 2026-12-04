```python
from itertools import product, combinations
from functools import lru_cache
from math import prod
from random import Random
from time import monotonic
from pysat.solvers import Solver

# Self-contained: no files from a previous run are needed.
start = monotonic()
P = [p for p in product(range(4), repeat=4) if p[0]==0 and
     all(p[i]<=1+max(p[:i]) for i in range(1,4))]
C = [(4*r+c,4*r+c+1,4*r+c+5,4*r+c+4) for r in range(3) for c in range(3)]
J = [next((j for j,v in enumerate(s) if v in (0,3,12,15)),4) for s in C]
K0 = [
[(0,1,0),(0,1,1),(0,1,2),(0,1,3),(1,1,0),(1,1,2),(1,1,3),(0,2,1),(0,2,2),(0,2,15)],
[(0,1,0),(0,1,1),(0,1,3),(1,1,0),(1,1,1),(1,1,2),(1,1,3),(0,2,1),(0,2,4),(0,2,15)],
[(0,1,0),(0,1,1),(0,1,2),(0,1,3),(1,1,0),(1,1,1),(1,1,3),(0,2,4),(0,2,8),(0,2,15)],
[(0,1,0),(0,1,2),(0,1,3),(1,1,0),(1,1,1),(1,1,2),(1,1,3),(0,2,2),(0,2,8),(0,2,15)],
[(o,1,b) for o in range(2) for b in range(4)]+[(0,2,b) for b in (0,1,2,4,8,15)]]
K = [K0[j] for j in J]
D = list(map(len,K))
ALL = [(1<<d)-1 for d in D]
S = [set() for _ in range(16)]
I = [[] for _ in S]
for i,s in enumerate(C):
    for j,v in enumerate(s):
        I[v].append((i,j))
        S[v].update((s[(j+1)%4],s[(j-1)%4]))

def base(o,L):
    path=[o]+list(range(4,3+L))+[(o+2)%4]
    return [(a,b,s) for a,b in zip(path,path[1:]) for s in ((o+1)%4,(o+3)%4)]

def tile(o,L,b):
    faces=[]; n=3+L
    for j,(u,v,w) in enumerate(base(o,L)):
        if b>>j&1:
            faces.extend(((u,v,n),(v,w,n),(w,u,n))); n+=1
        else: faces.append((u,v,w))
    adj=[set() for _ in range(n)]
    for f in faces:
        for u,v in combinations(f,2):
            adj[u].add(v); adj[v].add(u)
    return adj

G={}; R={}
for L in (1,2):
    for o in range(2):
        for b in range(1<<(2*L)):
            key=o,L,b
            a=G[key]=tile(*key)
            for p in P:
                rows=set()
                for tail in product(range(4),repeat=len(a)-4):
                    col=p+tail
                    if all(len({col[u] for u in ns})>=min(3,len(ns)) for ns in a[4:]):
                        rows.add(tuple(sum({1<<col[u] for u in ns}) for ns in a[:4]))
                R[key,p]=tuple(sorted(rows))

@lru_cache(None)
def sig(key,j):
    ans=[]
    for p in P:
        val={sum((15 if i==j or m.bit_count()>=3 else m)<<(4*i)
                 for i,m in enumerate(row)) for row in R[key,p]
             if j==4 or row[j].bit_count()>=min(3,len(G[key][j]))}
        keep=[]
        for x in sorted(val,key=lambda u:(-u.bit_count(),u)):
            if not any((x&y)==x for y in keep): keep.append(x)
        ans.append(tuple(keep))
    return tuple(ans)

SYM=[]
for fl,rt in product(range(2),range(4)):
    def tr(v):
        r,c=divmod(v,4)
        if fl: c=3-c
        for _ in range(rt): r,c=c,3-r
        return 4*r+c
    f=[]
    for i,s in enumerate(C):
        q=list(map(tr,s))
        h=next(h for h,t in enumerate(C) if set(t)==set(q))
        perm=[C[h].index(v) for v in q]
        rep={sig(k,J[h]):n for n,k in enumerate(K[h])}
        m=[]
        for o,L,b in K[i]:
            oo=perm[o]%2
            ff=list(map(set,base(oo,L)))
            bb=sum(1<<ff.index({perm[v] if v<4 else v for v in face})
                   for idx,face in enumerate(base(o,L)) if b>>idx&1)
            m.append(rep[sig((oo,L,bb),J[h])])
        assert sorted(m)==list(range(D[h]))
        f.append((h,tuple(m)))
    SYM.append(f)

@lru_cache(65536)
def warp(m,pm):
    return sum(1<<v for j,v in enumerate(pm) if m>>j&1)

def orbit(A):
    for f in SYM:
        B=[0]*9
        for i,(h,pm) in enumerate(f): B[h]=warp(A[i],pm)
        yield tuple(B)

def assemble(x):
    adj=[set() for _ in S]; mp=[]
    for i,k in enumerate(x):
        a=G[K[i][k]]; n=len(adj)
        t=list(C[i])+list(range(n,n+len(a)-4)); mp.append(t)
        adj.extend(set() for _ in a[4:])
        for v,ns in enumerate(a): adj[t[v]].update(t[u] for u in ns)
    return adj,mp

def witness(x,rng):
    a,mp=assemble(x)
    F=[[1]]
    def lit(v,c): return 4*v+c+1
    for v,ns in enumerate(a):
        F.append([lit(v,c) for c in range(4)])
        F.extend([-lit(v,c),-lit(v,d)] for c,d in combinations(range(4),2))
        F.extend([lit(u,c) for u in sorted(ns) for c in subset]
                 for subset in combinations(range(4),5-min(3,len(ns))))
    with Solver(name='g4',bootstrap_with=F) as s:
        s.set_phases([lit(v,rng.randrange(4)) for v in range(1,len(a))])
        if not s.solve(): return None
        mod=set(s.get_model())
    col=[next(c for c in range(4) if lit(v,c) in mod) for v in range(len(a))]
    assert all(len({col[u] for u in ns})>=min(3,len(ns)) for ns in a)
    rows=[tuple(sum({1<<col[mp[i][u]] for u in ns}) for ns in G[K[i][k]][:4])
          for i,k in enumerate(x)]
    return col,rows

@lru_cache(None)
def local(j,p):
    z=list(dict.fromkeys(p)); z += [c for c in range(4) if c not in z]
    t=tuple(z.index(c) for c in p)
    rem=[sum(1<<z[c] for c in range(4) if m>>c&1) for m in range(16)]
    # One bit per whole row, never one independent choice per corner.
    by=[]; end=[]; pos=0
    for key in K0[j]:
        first=pos
        for r in R[key,t]:
            if j<4 and r[j].bit_count()<min(3,len(G[key][j])): continue
            by.append(tuple(rem[m] for m in r)); pos+=1
        end.append(((1<<pos)-1)^((1<<first)-1))
    return by,end

@lru_cache(60000)
def rowbits(j,p,l,q):
    # q<16: require these named colors; q>=16: complete fixed base to three.
    by,_=local(j,p)
    if q<16: return sum(1<<a for a,r in enumerate(by) if r[l]&q==q)
    return sum(1<<a for a,r in enumerate(by) if (r[l]|(q-16)).bit_count()>=3)

@lru_cache(150000)
def support(j,p,dem):
    _,ends=local(j,p)
    m=-1
    for l,q in enumerate(dem):
        if q: m &= rowbits(j,p,l,q)
    return sum(1<<a for a,e in enumerate(ends) if m&e)

def box(x,col,rows,rng):
    pp=[tuple(col[v] for v in s) for s in C]
    dem=[[0]*4 for _ in C]
    def sup(i): return support(J[i],pp[i],tuple(dem[i]))
    A=list(map(sup,range(9)))
    vs=list(range(16)); rng.shuffle(vs)
    for v in vs:
        b=sum({1<<col[u] for u in S[v]})
        if len(I[v])==1 or b.bit_count()>=3: continue
        ways=[((i,j,16+b),) for i,j in I[v] if (rows[i][j]|b).bit_count()>=3]
        if b.bit_count()==1:
            for (i,j),(h,l) in combinations(I[v],2):
                for c,d in product(range(4),repeat=2):
                    if (b|1<<c|1<<d).bit_count()==3 and rows[i][j]>>c&1 and rows[h][l]>>d&1:
                        ways.append(((i,j,1<<c),(h,l,1<<d)))
        assert ways
        best=-1
        for changes in ways:
            ratio=1
            for i,j,q in changes:
                dem[i][j]=q
                ratio *= sup(i).bit_count()/A[i].bit_count()
                dem[i][j]=0
            score=ratio*(1+.00001*rng.random())
            if score>best: best,chosen=score,changes
        for i,j,q in chosen:
            dem[i][j]=q; A[i]=sup(i)
    assert all(m>>v&1 for m,v in zip(A,x))
    return tuple(A)

cv=Solver(name="cadical195")
vv=[]; top=0
for d in D:
    vs=list(range(top+1,top+1+d)); top+=d
    cv.add_clause(vs)
    for a,b in combinations(vs,2): cv.add_clause([-a,-b])
    vv.append(vs)
seen=set(); mem={}
def block(A):
    global top
    if A in seen: return
    seen.add(A); cl=[]
    for i,m in enumerate(A):
        if m==ALL[i]: continue
        if (i,m) not in mem:
            vs=vv[i]
            ins=[v for j,v in enumerate(vs) if m>>j&1]
            outs=[v for j,v in enumerate(vs) if not m>>j&1]
            if len(ins)==1: a=ins[0]
            elif len(outs)==1: a=-outs[0]
            else:
                top+=1; a=top
                cv.add_clause([-a]+ins); cv.add_clause([a]+outs)
            mem[i,m]=a
        cl.append(-mem[i,m])
    cv.add_clause(cl)

rng=Random(1873); n=0; exhausted=False; largest=0
print("choices",prod(D),"setup seconds",round(monotonic()-start,2),flush=True)
while monotonic()-start<250:
    if not cv.solve():
        exhausted=True; break
    mod=set(cv.get_model())
    x=tuple(next(i for i,v in enumerate(vs) if v in mod) for vs in vv)
    w=witness(x,rng)
    if w is None:
        print("REJECT",x,[K[i][v] for i,v in enumerate(x)],flush=True); break
    A=box(x,*w,rng)
    for B in orbit(A): block(B)
    n+=1
    largest=max(largest,prod(m.bit_count() for m in A))
    if n in (1,100,500,1000,2500,5000,10000) or n%20000==0:
        print("seeds",n,"box sizes",[m.bit_count() for m in A],
              "seconds",round(monotonic()-start,2),flush=True)
print("seeds",n,"distinct boxes",len(seen),"largest single box",largest,
      "exhausted",exhausted,"seconds",round(monotonic()-start,2),flush=True)
```
