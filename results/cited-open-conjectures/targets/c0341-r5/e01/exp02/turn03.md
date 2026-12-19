```python
from collections import Counter
from functools import lru_cache
from itertools import combinations

# Exhaust all disks with at most four insertions, not just random maximal disks.
# A (5:2) coloring is a homomorphism to the ten two-subsets of [5].
C = tuple((v,(v+1)%6) for v in range(6))
colors = [x for x in range(32) if x.bit_count()==2]
def typ(x,y):
    return 1 if x==y else 4 if x&y else 2
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
rep={}
def boundary(a):
    if len(a)==6:
        if not a[0]&a[-1]:
            k=tuple(sorted(sum(((x>>c)&1)<<i for i,x in enumerate(a)) for c in range(5)))
            rep[k]=a
        return
    for x in colors:
        if not x&a[-1]:
            boundary(a+(x,))
boundary((3,12))
laws=sorted(rep)
B=[rep[k] for k in laws]
full=(1<<len(B))-1
alternating=laws.index((0,21,21,42,42))
assert len(B)==13

# The three relations (equal, disjoint, overlap once) form a relation algebra.
# Composition eliminates a degree-two interior vertex without approximation.
compose={}
for r in range(8):
    for s in range(8):
        out=0
        for x in colors:
            for z in colors:
                if any(typ(x,y)&r and typ(y,z)&s for y in colors):
                    out |= typ(x,z)
        assert all(bool(out&typ(x,z)) ==
                   any(typ(x,y)&r and typ(y,z)&s for y in colors)
                   for x in colors for z in colors)
        compose[r,s]=out
path=[1]
for _ in range(4):
    path.append(compose[path[-1],2])
assert path==[1,2,5,6,7]
allowed={(r,i):sum(1<<j for j,y in enumerate(colors) if r&typ(x,y))
         for r in range(8) for i,x in enumerate(colors)}
bc={(u,v,r):sum(1<<j for j,q in enumerate(B) if r&typ(q[u],q[v]))
    for u,v in combinations(range(6),2) for r in range(8)}

@lru_cache(60000)
def residual(edges):
    mask=full
    n=max((v+1 for _,v,_ in edges),default=6)
    E=[[] for _ in range(n)]
    for u,v,r in edges:
        if v<6:
            mask &= bc[u,v,r]
        else:
            E[u].append((v,r))
            E[v].append((u,r))
    if n<=6:
        return mask
    def solve(ds):
        un=[v for v in range(6,n) if ds[v].bit_count()>1]
        if not un:
            return all(allowed[r,ds[u].bit_length()-1]&ds[v]
                       for u,v,r in edges)
        v=min(un,key=lambda i:(ds[i].bit_count(),-len(E[i])))
        for i in bits(ds[v]):
            d=ds.copy()
            d[v]=1<<i
            for u,r in E[v]:
                d[u] &= allowed[r,i]
                if not d[u]:
                    break
            else:
                if solve(d):
                    return True
        return False
    ans=0
    for j in bits(mask):
        ds=[1<<colors.index(x) for x in B[j]]+[1023]*(n-6)
        for u,v,r in edges:
            if u<6<=v:
                ds[v] &= allowed[r,ds[u].bit_length()-1]
        if all(ds) and solve(ds):
            ans|=1<<j
    return ans

def compress(n,edges,u,v,d):
    a=[{} for _ in range(n)]
    def put(i,j,r):
        r &= a[i].get(j,7)
        if r!=7:
            a[i][j]=a[j][i]=r
        return r!=0
    for i,j in edges:
        put(i,j,2)
    if not put(u,v,path[d]):
        return 0
    todo=[i for i in range(6,n) if len(a[i])<=2]
    alive=set(range(6,n))
    while todo:
        i=todo.pop()
        if i not in alive:
            continue
        alive.remove(i)
        nbr=list(a[i].items())
        for j,_ in nbr:
            del a[j][i]
        if len(nbr)==2:
            (j,r),(k,s)=nbr
            if not put(j,k,compose[r,s]):
                return 0
        for j,_ in nbr:
            if j in alive and len(a[j])<=2:
                todo.append(j)
    ids=list(range(6))+sorted(alive)
    names={v:i for i,v in enumerate(ids)}
    return residual(tuple(sorted((names[i],names[j],r) for i in ids
                                 for j,r in a[i].items() if i<j)))

def adjacency(n,E):
    a=[0]*n
    for u,v in E:
        a[u]|=1<<v
        a[v]|=1<<u
    return a
def step(a,x):
    z=0
    for v in bits(x):
        z |= a[v]
    return z
def moves(n,E,faces):
    a=adjacency(n,E)
    W=[]
    for v in range(n):
        w=[1<<v]
        for _ in range(4):
            w.append(step(a,w[-1]))
        W.append(w)
    for h,f in enumerate(faces):
        for i,j in combinations(range(len(f)),2):
            u,v=f[i],f[j]
            for d in range(1,min(4,19-n)+1):
                if d==1 and a[u]>>v&1 or W[u][5-d]>>v&1:
                    continue
                yield h,i,j,d

def perms():
    for sg in (1,-1):
        for h in range(6):
            def rot(s):
                return sum(1<<((h+sg*v)%6) for v in bits(s))
            yield tuple(laws.index(tuple(sorted(rot(t) for t in law))) for law in laws)
P=list(perms())
def orbit(mask):
    return {sum(1<<p[j] for j in bits(mask)) for p in P}

depths=[Counter() for _ in range(5)]
examples={}
worst=None
def visit(n,E,faces,hist,pm):
    global worst
    level=len(hist)+1
    cache={}
    for h,i,j,d in moves(n,E,faces):
        f=faces[h]
        u,v=f[i],f[j]
        if level==1 and (u!=0 or v>3):
            continue  # Representatives of endpoint pairs under D_6.
        k=(min(u,v),max(u,v),d)
        if d==4:
            m=pm
        elif k in cache:
            m=cache[k]
        else:
            m=cache[k]=compress(n,E,u,v,d)
        assert not m&~pm
        depths[level][m]+=1
        q=hist+((u,v,d),)
        if m not in examples:
            examples[m]=q
        if worst is None or m.bit_count()<worst[0]:
            worst=(m.bit_count(),q,m)
        if level<4:
            fresh=tuple(range(n,n+d-1))
            p=(u,)+fresh+(v,)
            F=faces[:h]+faces[h+1:]+(f[i:j+1]+fresh[::-1], f[j:]+f[:i+1]+fresh)
            visit(n+d-1,E+tuple(zip(p,p[1:])),F,q,m)

depths[0][full]=1
visit(6,C,(tuple(range(6)),),(),full)
allm=set()
for k,D in enumerate(depths):
    family={e for m in D for e in orbit(m)}
    allm.update(family)
    hist=Counter()
    for m,c in D.items():
        hist[m.bit_count()]+=c
    print('insertions',k,'histories (first ear normalized)',sum(D.values()),
          'by #laws',sorted(hist.items()),'distinct oriented profiles',len(family))
common=full
for m in allm:
    common &= m
print('all depths: profiles',len(allm),'universal exact five-atom laws',
      [laws[i] for i in bits(common)])
print('minimum pair overlap, even without discarding invalid seams:',
      min((m&p).bit_count() for m in allm for p in allm))
print('most restrictive disk: (#laws,insertions,mask)',worst)
print('alternating law obstructions:',
      [(m,h) for m,h in examples.items() if not (m>>alternating&1)][:8])
```
