```python
import tempfile, pathlib, sys, pickle
work = pathlib.Path(tempfile.mkdtemp(prefix="quadjoin_"))
src = r'''
from itertools import product, permutations
from collections import defaultdict, deque
from functools import lru_cache, reduce
from operator import or_
from time import monotonic

cache = lru_cache(None)
D4 = tuple(tuple((s + k*t) % 4 for k in range(4)) for t in (1,-1) for s in range(4))
PER = tuple(permutations(range(4)))
IM = {p:tuple(sum(1<<p[k] for k in range(4) if m>>k&1) for m in range(16)) for p in PER}
sat = tuple(15 if m.bit_count() >= 3 else m for m in range(16))
def union(xs): return reduce(or_, xs, 0)
@cache
def normalize_perms(c):
    inds = tuple(dict.fromkeys(c))
    return tuple(p for p in PER if all(p[x] == i for i,x in enumerate(inds)))
@cache
def normal(c,m):
    ps = normalize_perms(c)
    return (tuple(ps[0][x] for x in c),
            min(tuple(IM[p][z] for z in m) for p in ps))
C = tuple(c for c in product(range(4),repeat=4)
          if c == tuple(dict.fromkeys(c)).__class__(dict.fromkeys(c).keys()) and False)
C = tuple(c for c in product(range(4),repeat=4)
          if tuple(normalize_perms(c)[0][x] for x in c) == c)
def choices(c,i):
    b = 1<<c[i-1] | 1<<c[(i+1)%4]
    return tuple(m for m in range(1,16) if sat[m]==m and m&b==b)
options = {c:tuple(choices(c,i) for i in range(4)) for c in C}
states = sorted({normal(c,m) for c in C for m in product(*options[c])},
                key=lambda cm:(sum(z.bit_count() for z in cm[1]),cm))
idx = {s:i for i,s in enumerate(states)}
DOWN = []
for c,m in states:
    opts = [tuple(z for z in opt if z&v==z) for opt,v in zip(options[c],m)]
    DOWN.append(union(1<<idx[normal(c,y)] for y in product(*opts)))
@cache
def maxima(X):
    a=[]
    while X:
        i=X.bit_length()-1
        a.append(i)
        X &= ~DOWN[i]
    return tuple(a)
@cache
def rotate_state(i,k):
    c,m=states[i]; o=D4[k]
    return idx[normal(tuple(c[j] for j in o),tuple(m[j] for j in o))]
@cache
def rotate(P,k):
    h,d,X=P; o=D4[k]
    hh = ((h>>1)|((h&1)<<1)) if o[0]%2 else h
    return hh,tuple(d[j] for j in o),union(DOWN[rotate_state(i,k)] for i in maxima(X))
def canon(P):
    return min((rotate(P,k),k) for k in range(8))
@cache
def acc(P):
    h,d,X=P
    return frozenset(states[i][0] for i in maxima(X)
                     if all(z.bit_count()>=v for z,v in zip(states[i][1],d)))
@cache
def bypath(X):
    g=defaultdict(list)
    for i in maxima(X): g[states[i][0][:3]].append(i)
    return g
@cache
def fuse(i,j,req):
    c,m=states[i]; f,n=states[j]
    assert c[:3]==f[:3]
    X=0
    for p in PER:
        if any(p[x]!=x for x in c[:3]): continue
        t=IM[p]
        if (m[1]|t[n[1]]).bit_count()<req: continue
        cc=(c[0],c[3],c[2],p[f[3]])
        ss=(sat[m[0]|t[n[0]]],m[3],sat[m[2]|t[n[2]]],t[n[3]])
        X |= DOWN[idx[normal(cc,ss)]]
    return X
def join(P,Q):
    h,d,X=P; k,e,Y=Q
    if h&k&1: return None
    r=min(3,d[1]+e[1]-2)
    dd=(min(3,d[0]+e[0]-1),d[3],min(3,d[2]+e[2]-1),e[3])
    L,R=bypath(X),bypath(Y)
    Z=union(fuse(i,j,r) for t in L.keys()&R.keys() for i in L[t] for j in R[t])
    return ((h|k)&1),dd,Z

def faces(ts): return tuple(sorted(tuple(sorted(t)) for t in ts))
def incid(F):
    E=defaultdict(list)
    for a,b,c in F:
        for x,y,z in ((a,b,c),(a,c,b),(b,c,a)): E[x,y].append(z)
    return E
def fcanon(F):
    E=incid(F)
    def code(o):
        lab={v:i for i,v in enumerate(o)}
        q=deque((o[i-1],o[i]) for i in range(4))
        done=set()
        while q:
            u,v=q.popleft()
            for w in E[tuple(sorted((u,v)))]:
                t=tuple(sorted((u,v,w)))
                if t in done: continue
                done.add(t)
                if w not in lab: lab[w]=len(lab)
                q.extend(((u,w),(w,v)))
        assert len(done)==len(F)
        return faces(tuple(lab[x] for x in t) for t in F)
    return min(map(code,D4))
def core_levels(last):
    level={fcanon(((0,1,2),(0,2,3)))}
    for n in range(4,last+1):
        if n>4:
            seeds=set()
            for F in level:
                for t in F:
                    a,b,c=t
                    seeds.add(fcanon(faces([s for s in F if s!=t]+[(a,b,n-1),(a,c,n-1),(b,c,n-1)])))
            level=seeds
        todo=list(level)
        while todo:
            F=todo.pop(); E=incid(F)
            for (a,b),opp in E.items():
                if len(opp)!=2: continue
                c,d=opp
                if tuple(sorted((c,d))) in E: continue
                new=fcanon(faces([s for s in F if not(a in s and b in s)]+[(a,c,d),(b,c,d)]))
                if new not in level: level.add(new); todo.append(new)
        yield n,sorted(level)

def seed_profiles(F, markings=True):
    n=max(map(max,F))+1
    E=incid(F)
    N=[set() for _ in range(n)]
    for x,y in E: N[x].add(y); N[y].add(x)
    h=int((0,2) in E)+2*int((1,3) in E)
    facev=[sum(1<<v for v in t) for t in F]
    size=1<<len(F) if markings else 1
    touched=[0]*size; val=[0]*size
    for s in range(1,size):
        bit=s&-s; touched[s]=touched[s^bit]|facev[bit.bit_length()-1]
    for c in C:
        for extra in product(range(4),repeat=n-4):
            col=c+extra
            masks=tuple(sat[union(1<<col[w] for w in ns)] for ns in N)
            bad=sum(1<<v for v in range(4,n) if masks[v].bit_count()<min(3,len(N[v])))
            good=(sum(1<<i for i,(a,b,d) in enumerate(F) if len({col[a],col[b],col[d]})==3)
                  if markings else 0)
            s=good
            while True:
                T=touched[s]
                if not bad&~T:
                    m=tuple(15 if T>>v&1 else masks[v] for v in range(4))
                    val[s] |= DOWN[idx[normal(c,m)]]
                if not s: break
                s=(s-1)&good
    for s,X in enumerate(val):
        d=tuple(min(3,len(N[v])+((touched[s]>>v)&1)) for v in range(4))
        yield s,(h,d,X)

def expand(F,s):
    L=[]; n=max(map(max,F))+1
    for i,(a,b,c) in enumerate(F):
        if s>>i&1:
            L.extend(((a,b,n),(a,c,n),(b,c,n))); n+=1
        else: L.append((a,b,c))
    return faces(L)
def oriented(F,k):
    p=D4[k]; f={v:i for i,v in enumerate(p)}
    return faces(tuple(f.get(v,v) for v in t) for t in F)
def joined_faces(A,B):
    # Input orders (a,b,c,d), (a,b,c,e); output labels (a,d,c,e,b)=(0,1,2,3,4).
    n=max(map(max,A))+1
    f=(0,4,2,1); g=(0,4,2,3)
    return faces([tuple(f[x] if x<4 else x+1 for x in t) for t in A]+
                 [tuple(g[x] if x<4 else x+n-3 for x in t) for t in B])
'''
(work/"quad.py").write_text(src)
sys.path.insert(0,str(work))
from quad import *
print("workspace",str(work),"state orbits",len(states),flush=True)

# Retain a reconstructible representative for every profile, not just the beam.
seeds={}
for n,cores in core_levels(7):
    nmark=0
    for F in cores:
        for s,P in seed_profiles(F):
            K,k=canon(P)
            assert acc(K), ("bad seed",F,s)
            rec=(n+s.bit_count(),F,s,k)
            if K not in seeds or rec<seeds[K]: seeds[K]=rec
            nmark+=1
    print("order,cores,markings,cumulative profiles",n,len(cores),nmark,len(seeds),flush=True)

def seedfaces(P):
    _,F,s,k=seeds[P]
    return oriented(expand(F,s),k)

# Cross-check the interface calculation by exhaustive core colorings of actual joined disks.
small=sorted((P for P,r in seeds.items() if r[0]<=5),key=lambda p:(seeds[p],p))
checks=0
for P in small:
    for Q in small:
        for k,l in ((0,0),(1,0),(0,3),(4,1)):
            J=join(rotate(P,k),rotate(Q,l))
            if J is None: continue
            F=joined_faces(oriented(seedfaces(P),k),oriented(seedfaces(Q),l))
            direct=next(seed_profiles(F,False))[1]
            assert J==direct, (F,J[:2],direct[:2],(J[2]^direct[2]).bit_count())
            checks+=1
print("independent full-profile checks",checks,flush=True)

# Minimum accepting boundary-pattern count first; then smallest entire down-set.
order=sorted(seeds,key=lambda p:(len(acc(p)),p[2].bit_count(),seeds[p][0],p))
pool=order[:20]
new={}; legal=reject=0; best=16
for u,P in enumerate(pool):
    for Q in pool[:u+1]:
        for A,ka in sorted({rotate(P,k):k for k in range(8)}.items()):
            for B,kb in sorted({rotate(Q,k):k for k in range(8)}.items()):
                J=join(A,B)
                if J is None: reject+=1; continue
                legal+=1
                K,k=canon(J)
                best=min(best,len(acc(K)))
                if not acc(K):
                    F=joined_faces(oriented(seedfaces(P),ka),oriented(seedfaces(Q),kb))
                    print("CANDIDATE bounded triangles",F,flush=True)
                    raise RuntimeError("independent UNSAT check required")
                if K not in seeds and K not in new: new[K]=(P,ka,Q,kb,k)
with (work/"round1.pkl").open("wb") as out: pickle.dump((seeds,new),out)
print("beam,legal,chord rejects,new profiles,min accepting boundary patterns",
      len(pool),legal,reject,len(new),best,flush=True)
```
