```python
from functools import cache, lru_cache
from itertools import permutations
from collections import Counter
from time import monotonic

# A context is the selected part of the suffix, including disjoint matching
# edges. Its first bag is the boundary. All other isolated vertices can be
# ignored for compatibility (their contribution to order is counted separately).
shapes = [(), ((0,1),), ((0,1),(1,2)), ((0,1),(2,3)),
          ((0,1),(1,2),(2,3))]
degrees = {(), (1,1), (1,1,2), (1,1,1,1), (1,1,2,2)}
@cache
def canonical(b, edges):
    old = sorted({i for e in edges for i in e if i>=b})
    def renamed(p):
        d = dict(zip(old,p))
        return tuple(sorted(tuple(sorted((d.get(i,i),d.get(j,j)))) for i,j in edges))
    return b, min(renamed(p) for p in permutations(range(b,b+len(old))))

raw = set()
for es in shapes:
    n = 1+max((v for e in es for v in e),default=-1)
    for b in range(4):
        for boundary in permutations(range(n+3),b):
            labels = {v:i for i,v in enumerate(boundary)}
            labels.update({v:b+j for j,v in enumerate(v for v in range(n) if v not in labels)})
            raw.add(canonical(b,tuple((labels[i],labels[j]) for i,j in es)))
raw = sorted(raw)

def glue_ok(X,Q,broken):
    b,es = X
    c,fs = Q
    if len(es)+len(fs)+b*c-int(broken and b*c>0)>3:
        return False
    deg = Counter((0,v) for e in es for v in e)
    deg.update((1,v) for f in fs for v in f)
    for i in range(b):
        for j in range(c):
            if not (broken and i==j==0):
                deg[0,i] += 1
                deg[1,j] += 1
    return tuple(sorted(deg.values())) in degrees

def quotient(broken):
    ids, cls, reps = {}, {}, []
    for Q in raw:
        mask = sum(1<<j for j,X in enumerate(raw) if glue_ok(X,Q,broken))
        if mask not in ids:
            ids[mask]=len(reps)
            reps.append(Q)
        cls[Q]=ids[mask]
    return cls,reps
reg, rr = quotient(False)
exc, er = quotient(True)
print('raw contexts, regular classes, crossing-deletion classes:',len(raw),len(rr),len(er),flush=True)

alphabet = (1,2,-2,3,-3,-4)
def prepare(b,reps,cross=False,inside=False,oldexc=False):
    rows = []
    cap = min(abs(b), (3 if inside else 2) if b<0 else b)
    for d,tail in reps:
        row = []
        for c in range(cap+1):
            es = [(i+c,j+c) for i,j in tail]
            if b<0:
                es.extend((i,j) for i in range(c) for j in range(i+1,c)
                          if not (inside and (i,j)==(0,1)))
            es.extend((i,c+j) for i in range(c) for j in range(d)
                      if not (cross and i==j==0))
            if len(es)>3 or tuple(sorted(Counter(v for e in es for v in e).values())) not in degrees:
                continue
            q = canonical(c,tuple(es))
            row.append((c,(exc if oldexc else reg)[q]))
        rows.append(tuple(row))
    return rows

rules = {b:(prepare(b,rr),prepare(b,er,cross=True),
            prepare(b,rr,oldexc=True),prepare(b,rr,inside=True) if b<0 else None)
         for b in alphabet}
q0,q1,q2 = (reg[canonical(0,shapes[i])] for i in (0,1,3))
start = (tuple(0 for _ in rr),tuple(0 for _ in er))

@cache
def step(D,b):
    # A[q] = best prefix order compatible with q; B[q] allows the cut
    # edge between the two distinguished boundary vertices to be deleted.
    A,B = D
    normal,cross,join,inside = rules[b]
    def vals(U,rows):
        return tuple(max(c+U[j] for c,j in row) for row in rows)
    a = vals(A,normal)
    z = a[q0]
    nd = tuple(v-z for v in a),tuple(v-z for v in vals(A,cross))
    # An earlier deletion gains one iff some ordinarily maximizing choice
    # of c gives a parent context on which that deletion gained one.
    parent = tuple(sum(1<<j for j in {j for c,j in row if c+A[j]==v})
                   for v,row in zip(a,normal))
    def gains(U,rows):
        y = vals(U,rows)
        assert all(w-v in (0,1) for w,v in zip(y,a))
        return sum(1<<i for i,(w,v) in enumerate(zip(y,a)) if w>v)
    return nd,z,parent,gains(B,join),gains(A,inside) if inside else 0

@lru_cache(120000)
def advance(parent,gain):
    return sum(1<<i for i,mask in enumerate(parent) if mask&gain)

@lru_cache(120000)
def obstacle(P,gains,jnew,inew):
    # Only inclusion-minimal gain masks matter: every deletion must gain.
    ms = {advance(P,x) for x in gains}
    ms.update(jnew)
    ms.update(inew)
    if 0 in ms:
        return None
    small = []
    for x in sorted(ms,key=lambda m:(m.bit_count(),m)):
        if all(y&x!=y for y in small):
            small.append(x)
    return tuple(small)

@cache
def finish(A,h):
    opts = [(h+A[q0],q0)]
    if h: opts.append((h+1+A[q1],q1))
    if h>=2: opts.append((h+2+A[q2],q2))
    r=max(v for v,j in opts)
    return r,sum(1<<j for v,j in opts if v==r)

# Independent cover/density upper bound from turn 2.
def extend(t,d,b):
    nd=max(0,(b if b>0 else 1)-d)
    return t+abs(b)-nd,nd
def edges(prev,b):
    return prev*abs(b)+(b*(b+1)//2 if b<0 else 0)
@cache
def future(t,d,prev,u4):
    v=4-t*t+int(t==0)
    for b in alphabet:
        if b==-4 and u4: continue
        nt,nd=extend(t,d,b)
        if nt<=18:
            v=max(v,2*edges(prev,b)+future(nt,nd,abs(b),u4 or b==-4))
    return v

# Check the context/gain implementation directly on labelled subsets.
from random import Random
rng=Random(311)
def brute(w,h):
    V=0
    E=[]
    reps=[]
    prev=[]
    for b in w:
        bag=list(range(V,V+abs(b)))
        V+=abs(b)
        if prev:
            reps.append((prev[0],bag[0]))
            E.extend((i,j) for i in prev for j in bag)
        if b<0:
            reps.append(tuple(bag[:2]))
            E.extend((i,j) for i in bag for j in bag if i<j)
        prev=bag
    E.extend((V+2*j,V+2*j+1) for j in range(h))
    n=V+2*h
    def r(skip):
        adj=[0]*n
        for i,j in E:
            if (i,j)!=skip:
                adj[i]|=1<<j
                adj[j]|=1<<i
        best=0
        for S in range(1<<n):
            if S.bit_count()<=best: continue
            ds=[(x&S).bit_count() for i,x in enumerate(adj) if S>>i&1 and x&S]
            if tuple(sorted(ds)) in degrees: best=S.bit_count()
        return best
    D,z,gains=start,0,[]
    for i,b in enumerate(w):
        D,d,P,jm,im=step(D,b)
        z+=d
        gains=[advance(P,x) for x in gains]+([jm] if i else [])+([im] if b<0 else [])
    r0,M=finish(D[0],h)
    assert r(None)==z+r0
    assert [r(e) for e in reps]==[z+r0+bool(x&M) for x in gains]
    if h: assert r(E[-1])==z+2+finish(D[0],h-1)[0]
for _ in range(60):
    w=tuple(rng.choice(alphabet) for _ in range(rng.randrange(1,5)))
    h=rng.randrange(3)
    if sum(map(abs,w))+2*h<=13: brute(w,h)
print('labelled subset checks passed',flush=True)

C=Counter()
seen={}
end=monotonic()+240
class Hit(Exception): pass
class Deadline(Exception): pass
def dfs(w,N,E,t,d,u4,D,z,gains):
    C['visits']+=1
    if C['visits']%2048==0 and monotonic()>end: raise Deadline
    prev=abs(w[-1]) if w else 0
    key=(N,t,d,prev,u4,D,gains,z)
    if seen.get(key,-1)>=E:
        C['prefixes subsumed']+=1
        return
    seen[key]=E
    if w and (len(w)>1 or w[0]<0):
        for h in range(19-t):
            rz,M=finish(D[0],h)
            r=z+rz
            s=r-3
            n=N+2*h
            m=n-s
            if s<4 or m<5 or m%2!=1 or 2*(E+h)<=m*m-2*m-3: continue
            C['strict stops']+=1
            if h and 2+finish(D[0],h-1)[0]!=rz+1:
                C['failed matching']+=1
            elif any(not (x&M) for x in gains):
                C['failed path edge']+=1
            else:
                print('HIT signed bags, matching,n,s,m,R,eF,eG:',w,h,n,s,m,r,E+h,n*(n-1)//2-E-h,flush=True)
                raise Hit
    for b in alphabet:
        if b==-4 and u4: continue
        nt,nd=extend(t,d,b)
        if nt>18: continue
        ne=E+edges(prev,b)
        uu=u4 or b==-4
        if 2*ne+future(nt,nd,abs(b),uu)<=0:
            C['density prunes']+=1
            continue
        D1,dz,P,jm,im=step(D,b)
        gs=obstacle(P,gains,(jm,) if w else (), (im,) if b<0 else ())
        if gs is None:
            C['unchangeable deletion prunes']+=1
            continue
        dfs(w+(b,),N+abs(b),ne,nt,nd,uu,D1,z+dz,gs)
try:
    dfs((),0,0,0,0,False,start,0,())
    status='COMPLETE'
except Deadline:
    status='PARTIAL'
except Hit:
    status='HIT'
print(status,dict(C),'distinct prefix keys',len(seen),'base transitions',step.cache_info())
```
