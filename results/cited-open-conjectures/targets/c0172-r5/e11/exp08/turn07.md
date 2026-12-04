```python
from itertools import combinations as C, product
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
from pysat.solvers import Solver

# Split along z0 z1 z2. Each sector has an independently triangulated
# inner heptagon and outer pentagon; allow the cross family's interior
# vertex anywhere in the pentagon. A rainbow separator is sufficient
# for a positive certificate, never for a negative one.
start=monotonic()
K=range(4)
rim=(3,7,11)
def edge(a,b): return min(a,b),max(a,b)
def edges(f): return {edge(a,b) for t in f for a,b in C(t,2)}
def mp(i):
    j=(i+1)%3
    return (0,1+4*i,2+4*i,3+4*i,4+4*i,13+i,4+4*j,3+4*j,2+4*j,1+4*j,16+i)
@lru_cache(None)
def poly(p):
    if len(p)<3: return ((),)
    return tuple(((p[0],p[k],p[-1]),)+u+v for k in range(1,len(p)-1)
                 for u in poly(p[:k+1]) for v in poly(p[k:]))
def outerpolys():
    p=(3,4,5,6,7)
    for f in poly(p): yield f,0
    for k in range(3,6):
        for ns in C(range(5),k):
            arcs=[tuple(p[i%5] for i in range(a,b+1)) for a,b in zip(ns,ns[1:]+(ns[0]+5,))]
            for ff in product(*(poly(a) for a in arcs)):
                yield tuple((10,a[0],a[-1]) for a in arcs)+sum(ff,()),1
def assemble(fs,ms):
    N=defaultdict(set); F=[]
    for i,(f,m) in enumerate(zip(fs,ms)):
        p=mp(i)
        for a,b in edges(f): N[p[a]].add(p[b]); N[p[b]].add(p[a])
        F.extend(tuple(p[a] for a in t) for t in m)
    return N,F
def color(a,c): return 1+4*a+c
def init(S,N):
    for a in N:
        q=[color(a,c) for c in K]
        S.add_clause(q)
        for u,v in C(q,2): S.add_clause([-u,-v])
    for c,a in enumerate(rim): S.add_clause([color(a,c)])
def decode(S,N):
    model=set(S.get_model())
    return {v:next(c for c in K if color(v,c) in model) for v in N}
def maxima(xs): return [s for s in xs if not any(s!=t and s&t==s for t in xs)]
def subsetsets(m): return [s for s in range(8) if s&m==s]
def capabilities(N,F):
    # For one actual inner marking, enumerate the whole downward-closed
    # family of rim subsets it can satisfy with the same inner assignment.
    prot=set(v for f in F for v in f)
    defer={v:90+i for i,v in enumerate(rim)}
    possible=0
    with Solver(name='g3') as S:
        init(S,N)
        for a,b in edges(F):
            for c in K: S.add_clause([-color(a,c),-color(b,c)])
        for a,W in N.items():
            if a in prot: continue
            for bad in C(K,min(len(W),3)-1):
                clause=[color(b,c) for b in W for c in K if c not in bad]
                if a in defer: clause.append(defer[a])
                S.add_clause(clause)
        for s in (7,3,5,6,1,2,4,0):
            if possible>>s&1: continue
            if S.solve(assumptions=[-defer[a] for i,a in enumerate(rim) if s>>i&1]):
                col=decode(S,N)
                deficit={v for v,W in N.items() if v not in prot and len({col[b] for b in W})<min(3,len(W))}
                assert deficit<=set(rim) and all(len({col[b] for b in f})==3 for f in F)
                got=sum(1<<i for i,v in enumerate(rim) if v not in deficit)
                assert got&s==s
                possible|=sum(1<<t for t in subsetsets(got))
    return possible
def rotate_mask(s): return ((s<<1)&7)|(s>>2)
def rotate_caps(c): return sum(1<<rotate_mask(s) for s in range(8) if c>>s&1)

inner=[]
for f in poly((0,1,2,3,7,8,9)):
    E=edges(f)
    h={(1,7),(2,7)}<=E or {(3,8),(3,9)}<=E
    x=any((a,b) in E for a in (1,2) for b in (8,9))
    if not(h or x): continue
    def mask(s):
        return sum(1<<i for i,(a,b) in enumerate([(0,2),(0,3),(1,3)]) if edge(s[a],s[b]) in E)
    elig=tuple(t for t in f if {1,2,8,9}.isdisjoint(t))
    for j in range(1<<len(elig)):
        inner.append((f,tuple(t for i,t in enumerate(elig) if j>>i&1),mask((0,1,2,3)),mask((0,9,8,7)),not x))
I=Counter()
for ids in product(range(len(inner)),repeat=3):
    rots=[ids,ids[2:]+ids[:2],ids[1:]+ids[:1]]
    if ids!=min(rots): continue
    A=[inner[i] for i in ids]
    if any(A[i][3]&A[(i+1)%3][2] for i in range(3)): continue
    N,F=assemble([a[0] for a in A],[a[1] for a in A])
    # z vertices share their two other rim vertices with the outside;
    # their final threshold is 3, not a local boundary threshold.
    assert all(len(N[v])>=3 for v in rim)
    caps=capabilities(N,F)
    restricted=sum(int(a[4])<<i for i,a in enumerate(A))
    for j in range(len(set(rots))):
        I[caps,restricted]+=1
        caps=rotate_caps(caps); restricted=rotate_mask(restricted)
print('inner marked sectors',len(inner),'admissible ordered marked triples',sum(I.values()),
      'exact rainbow-rim capability hist',sorted(Counter({c:sum(n for (d,r),n in I.items() if d==c) for c,r in I}).items()),
      'seconds',round(monotonic()-start,1),flush=True)

@lru_cache(None)
def universe(k):
    u=(1<<(1<<k))-1
    yes=[]
    for i in range(k):
        width=1<<i
        yes.append(u//((1<<width)+1)<<width)
    return u,yes

def evaluate(N,F,caps):
    # Bit j of pending denotes the actual subset of eligible faces whose
    # mask is j. One verified coloring usually settles many subsets at once.
    U,Y=universe(len(F)); pending=U
    inc={a:[k for k,f in enumerate(F) if a in f] for a in N}
    A=maxima([s for s in range(8) if caps>>s&1])
    if not A: return 0,U.bit_count(),0,0
    sel=[100+i for i in range(len(F))]
    opt=[150+j for j in range(len(A))]
    good=bad=steps=rejects=0
    with Solver(name='g3') as S:
        init(S,N); S.add_clause(opt)
        for k,f in enumerate(F):
            for u,v in C(f,2):
                for c in K: S.add_clause([-sel[k],-color(u,c),-color(v,c)])
        for a,W in N.items():
            pre=[sel[k] for k in inc[a]]
            if a in rim: pre.extend(opt[j] for j,s in enumerate(A) if s>>rim.index(a)&1)
            for pair in C(K,min(len(W),3)-1):
                S.add_clause(pre+[color(b,c) for b in W for c in K if c not in pair])
        # Exactly one inner coverage option must account for all exemptions.
        for u,v in C(opt,2): S.add_clause([-u,-v])
        assert all(len(N[v])>=3 for v in rim)
        while pending:
            j=(pending&-pending).bit_length()-1
            ass=[v if j>>k&1 else -v for k,v in enumerate(sel)]
            steps+=1
            if S.solve(assumptions=ass):
                col=decode(S,N)
                valid=U
                for k,f in enumerate(F):
                    if len({col[a] for a in f})!=3: valid&=~Y[k]
                deficient={v for v,W in N.items() if len({col[b] for b in W})<min(len(W),3)}
                incmask={}
                for a in deficient:
                    p=0
                    for k in inc[a]: p|=Y[k]
                    incmask[a]=p
                    if a not in rim: valid&=p
                match=0
                for s in A:
                    w=valid
                    for i,a in enumerate(rim):
                        if a in deficient and not(s>>i&1): w&=incmask[a]
                    match|=w
                hit=pending&match
                assert hit>>j&1
                good+=hit.bit_count()
            else:
                hit=pending
                for a in S.get_core() or ():
                    k=abs(a)-100
                    hit &= Y[k] if a>0 else ~Y[k]
                assert hit>>j&1
                bad+=hit.bit_count(); rejects+=1
            pending^=hit
    return good,bad,steps,rejects

outer=list(outerpolys())
assert len(outer)==26
levels=Counter(); work=Counter(); previous={}
capslist=sorted({c for c,r in I},key=lambda c:(c.bit_count(),c))
# Conjugate cached counts under simultaneous rotation of cores/capabilities.
def key(ids,c):
    return min((ids,c),(ids[2:]+ids[:2],rotate_caps(c)),(ids[1:]+ids[:1],rotate_caps(rotate_caps(c))))
for count in range(4):
    st=monotonic(); block=Counter()
    for ids in product(range(26),repeat=3):
        n=sum(outer[k][1]<<i for i,k in enumerate(ids))
        if n.bit_count()!=count: continue
        O=[outer[k][0] for k in ids]
        N,F=assemble(O,O)
        total=1<<len(F)
        for c in capslist:
            mult=sum(v for (d,r),v in I.items() if d==c and not(r&n))
            if not mult: continue
            block['tested']+=mult*total
            k=key(ids,c)
            if k not in previous:
                smaller=[a for a in capslist if a!=c and a&c==a]
                if any(previous.get(key(ids,a))==total for a in smaller):
                    previous[k]=total
                else:
                    g,b,steps,rej=evaluate(N,F,c)
                    previous[k]=g
                    work['outer SAT calls']+=steps; work['negative rainbow subcubes']+=rej
                    if b and not levels['first miss printed']:
                        print('first fixed-rainbow miss (not a graph UNSAT):',ids,'inner capabilities',c,
                              'failing outer markings',b,flush=True)
                        levels['first miss printed']=1
            g=previous[k]
            block['certified']+=mult*g
        if monotonic()-start>275:
            print('PARTIAL level',count,dict(block),'work',dict(work),flush=True)
            print('completed lower levels',dict(levels),flush=True)
            raise SystemExit
    levels['tested']+=block['tested']; levels['certified']+=block['certified']
    print('outer interior count',count,dict(block),'running totals',dict(levels),
          'work',dict(work),'seconds',round(monotonic()-st,1),flush=True)
```
