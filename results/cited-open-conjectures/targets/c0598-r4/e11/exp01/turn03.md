```python
import itertools as I
import time, random
from collections import Counter
import numpy as np
from pysat.solvers import Minicard

# A necessary-condition search for the full family, not a search assuming
# N(2)={1,3} or a common zero-mask witness. Each relaxation names C6 and,
# optionally, one actual exterior vertex. Cops may use all named vertices.
# An unnamed robber is typed by its entire adjacency to the named graph.
# A possible robber transition must be realizable on the named graph plus
# its two endpoints. Different transitions need not be jointly realizable.
clock=time.monotonic
start=clock()
rng=random.Random(6319)
A={9,18,36,21,42}
cyc=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
def append(g,m):
    return tuple(s|(((m>>i)&1)<<len(g)) for i,s in enumerate(g))+(m,)
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b
def pairs(k): return list(I.combinations(range(k),2))
P6=np.zeros(32768,dtype=bool)
pe={ij:i for i,ij in enumerate(pairs(6))}
for p in I.permutations(range(6)):
    P6[sum(1<<pe[tuple(sorted(e))] for e in zip(p,p[1:]))]=True
assert P6.sum()==360

def oldcode(g,vs):
    return sum(1<<pe[i,j] for i,j in pairs(len(vs)) if g[vs[i]]>>vs[j]&1)
def maskcode(ms,vs,col):
    return sum(((ms>>u)&1)<<pe[i,col] for i,u in enumerate(vs))
def transitions(g):
    k=len(g)
    ms=np.arange(1<<k,dtype=np.int32)
    keep=np.ones(len(ms),bool)
    for vs in I.combinations(range(k),5):
        keep &= ~P6[oldcode(g,vs)|maskcode(ms,vs,5)]
    ms=ms[keep]
    ok=[np.ones((len(ms),len(ms)),bool) for _ in range(2)]
    for vs in I.combinations(range(k),4):
        base=(oldcode(g,vs)|maskcode(ms,vs,4)[:,None]|maskcode(ms,vs,5)[None,:])
        for e in (0,1):
            ok[e] &= ~P6[base|(e<<pe[4,5])]
    return list(map(int,ms)),ok

domain,pair=transitions(cyc)
di={m:i for i,m in enumerate(domain)}
uniq=tuple(1<<i for i in range(64))
ALL=sum(uniq[m] for m in domain)
assert 2 not in domain and 8 not in domain
X=[m for m in domain if m&14==2]
Y=[m for m in domain if m&14==8]
assert all(m&49 for m in X+Y)
print("cycle types, exterior X and Y domains:",len(domain),X,Y,flush=True)

class Game:
    def __init__(self,anchor):
        g=cyc if anchor is None else append(cyc,anchor)
        k=self.k=len(g)
        ms, (_,edges)=transitions(g)
        self.ms=ms
        self.types=[None]*k+[m&63 for m in ms]
        self.encode=[0]*64
        for j,m in enumerate(ms,k): self.encode[m&63]|=1<<j
        nb=[(s|1<<i)|sum(1<<(k+j) for j,m in enumerate(ms) if m>>i&1)
            for i,s in enumerate(g)]
        for j,m in enumerate(ms):
            nb.append(m|(1<<(k+j))|sum(1<<(k+int(v)) for v in np.flatnonzero(edges[j])))
        size=k+len(ms)
        # Closed possible robber neighborhoods for each 8-bit chunk.
        self.diltab=[]
        for i in range(0,size,8):
            t=[0]*256
            for z in range(1,256):
                j=i+(z&-z).bit_length()-1
                t[z]=t[z&(z-1)]|(nb[j] if j<size else 0)
            self.diltab.append(t)
        self.cs=list(I.combinations_with_replacement(range(k),3))
        ix={c:i for i,c in enumerate(self.cs)}
        self.root=ix[1,2,3]
        self.safe=[((1<<size)-1)&~(nb[i]|nb[j]|nb[l]) for i,j,l in self.cs]
        self.moves=[tuple(sorted({ix[tuple(sorted(v))] for v in I.product(*(
            bits(g[i]|1<<i) for i in c))})) for c in self.cs]
        self.cache={}
    def run(self,support,depth):
        key=(support,depth)
        if key in self.cache:return self.cache[key]
        allowed=(1<<self.k)-1
        for m in bits(support): allowed|=self.encode[m]
        W=[s&allowed for s in self.safe]
        d=0
        while d<depth and W[self.root]&32:
            ds={}
            for w in set(W):
                z=w; u=0
                for tab in self.diltab:
                    u|=tab[z&255]
                    z>>=8
                    if not z:break
                ds[w]=u
            R=[ds[w] for w in W]
            V=[]
            for w,vs in zip(W,self.moves):
                for i in vs:
                    w&=R[i]
                    if not w:break
                V.append(w)
            d+=1
            if V==W:break
            W=V
        b=bool(W[self.root]&32)
        self.cache[key]=b
        return b

games={}
def game(a):
    if a not in games: games[a]=Game(a)
    return games[a]
# A learned clause (anchor, absent-set, depth) says that survival through
# depth and presence of the anchor require some type in the absent-set.
# The clause is certified by rerunning the relaxation on its complement.
learned=[]
def cut(a,s,d):
    G=game(a)
    missing=list(bits(ALL&~s))
    rng.shuffle(missing)
    # First add entire blocks; this also handles unconditional obstructions.
    for block in (missing,missing[:len(missing)//2],missing[len(missing)//2:]):
        z=s|sum(uniq[m] for m in block)
        if not G.run(z,d): s=z
    for m in missing:
        if s&uniq[m]:continue
        z=s|uniq[m]
        if not G.run(z,d):s=z
    assert not G.run(s,d)
    learned.append((a,ALL&~s,d))
    return learned[-1]

# Try a direct full-support test and collect globally necessary single
# types first. This step is independent of the order budget.
base=game(None)
for d in (1,2,3):
    must=[m for m in domain if not base.run(ALL^uniq[m],d)]
    print("C6-only universal single-type necessities at depth",d,must,flush=True)
    for m in must: learned.append((None,uniq[m],d))

def budget(n,sx,sy,d,secs):
    end=clock()+secs
    S=Minicard()
    # Unary multiplicities allow more than one vertex of a type. They
    # enforce the exact order, exact two splits, and six degree bounds.
    nv=0
    def var():
        nonlocal nv
        nv+=1
        return nv
    def cl(ls):S.add_clause(list(ls))
    def at(ls,k):
        if k<0:cl([])
        elif k<len(ls):S.add_atmost(ls,k)
    def eq(ls,k):
        at(ls,k);at([-v for v in ls],len(ls)-k)
    copies={}
    for m in domain:
        cap=sx-1 if m in X else sy-1 if m in Y else n-6
        if m:cap=min(cap,n-15)
        vs=copies[m]=[var() for _ in range(cap)]
        for p,q in zip(vs,vs[1:]):cl([-q,p])
    b={m:vs[0] for m,vs in copies.items()}
    ls=[v for vs in copies.values() for v in vs]
    eq(ls,n-6)
    eq([v for m in X for v in copies[m]],sx-1)
    eq([v for m in Y for v in copies[m]],sy-1)
    for i in range(6):at([v for m in domain if m>>i&1 for v in copies[m]],n-15)
    cl([b[0]])
    touch=[m for m in domain if m and pair[1][di[m],di[0]]]
    at([-b[m] for m in touch],len(touch)-3)
    for clss in (A,set(touch)-A):cl([b[m] for m in touch if m in clss])
    for m,q in I.combinations(domain,2):
        i,j=di[m],di[q]
        if not(pair[0][i,j] or pair[1][i,j]):cl([-b[m],-b[q]])
    # Count compulsory neighbors of an actual exterior representative,
    # including all copies of forced-adjacent types.
    for m in domain:
        forced=[v for q in domain if q!=m and not pair[0][di[m],di[q]]
                and pair[1][di[m],di[q]] for v in copies[q]]
        k=n-13-m.bit_count()
        if k<len(forced):
            aux=[]
            for v in forced:
                z=var();cl([-b[m],-v,z]);aux.append(z)
            at(aux,k)
    # At least 12 vertices in H; 0,4,5 are in H and nonneighbors of
    # 2 are the only possible additional H members.
    at([v for m in domain if m&4 for v in copies[m]],n-15)
    def load(tr):
        a,bad,t=tr
        if t<=d:cl(([] if a is None else [-b[a]])+[b[m] for m in bits(bad)])
    for tr in learned:load(tr)
    models=0
    try:
        while clock()<end:
            S.conf_budget(3000)
            sat=S.solve_limited()
            if sat is None:continue
            if not sat:return "UNSAT",models,None
            models+=1
            mod=set(v for v in S.get_model() if v>0)
            s=sum(uniq[m] for m in domain if b[m] in mod)
            anchors=list(bits(s))
            anchors.sort(key=lambda m:(m not in (42,34,40,0),m))
            for a in [None]+anchors:
                if not game(a).run(s,d):
                    tr=cut(a,s,d); load(tr)
                    break
            else:
                return "RELAXED-SAT",models,[(m,sum(v in mod for v in copies[m])) for m in bits(s)]
        return "UNKNOWN",models,None
    finally:S.delete()

record={}
for n in range(19,33):
    for sx,sy in ((5,2),(4,3)):
        if clock()-start>267:break
        status,num,w=budget(n,sx,sy,3,6.0)
        print(n,(sx,sy),"W3 necessary-profile test:",status,"models",num,
              "learned clauses",len(learned),flush=True)
        if w and (sx,sy) not in record:
            record[sx,sy]=(n,w)
            print("FIRST RELAXED W3 multiplicities (not a graph):",n,(sx,sy),w,flush=True)
print("global obstruction counts (depth,clause width including anchor):",
      sorted(Counter((d,z.bit_count()+(a is not None)) for a,z,d in learned).items()))
print("small obstructions (anchor, required disjunction, depth):",
      [(a,list(bits(z)),d) for a,z,d in learned if z.bit_count()<=2][:70])
```
