```python
from itertools import product, permutations
from functools import lru_cache
from hashlib import sha256
from time import monotonic
from heapq import heappush, heappop

clock = monotonic()
def cap(a): return 15 if a.bit_count() >= 3 else a
S = [(u,r,a,b) for u,r,a,b in product(range(4),range(4),range(1,16),range(1,16))
     if a==cap(a) and b==cap(b) and a>>r&1 and b>>u&1]
idx = {s:i for i,s in enumerate(S)}
bits = [1<<i for i in range(len(S))]
assert len(S)==400
cm = [sum(bits[i] for i,s in enumerate(S) if s[0]==c) for c in range(4)]
class T:
    def __init__(self, rows): self.r=tuple(rows)
@lru_cache(maxsize=180000)
def image(t,m):
    y=0
    while m:
        v=m&-m; y|=t.r[v.bit_length()-1]; m-=v
    return y
actions=[]
for p in permutations(range(4)):
    pm=[sum(1<<p[c] for c in range(4) if m>>c&1) for m in range(16)]
    actions.append(T(bits[idx[p[u],p[r],pm[a],pm[b]]] for u,r,a,b in S))
orbits={}; seen=set()
for i in range(400):
    if i not in seen:
        orbits[i]={p.r[i].bit_length()-1:p for p in actions}
        seen.update(orbits[i])
reps=sorted(orbits,key=lambda i:(S[i][2].bit_count()+S[i][3].bit_count(),i))
def lift(f):
    r=[0]*400
    for i,oo in orbits.items():
        y=f(i)
        for j,p in oo.items(): r[j]=image(p,y)
    return T(r)
def compose(x,y): return lift(lambda i:image(y,x.r[i]))
def subset(x,y): return all(x.r[i]&~y.r[i]==0 for i in reps)
def weight(x): return sum(x.r[i].bit_count()*len(o) for i,o in orbits.items())

# Independent move generation: exchange the core and rim roles to get R.
def step(i,rim):
    u,r,a,b=S[i]
    if rim: u,r,a,b=r,u,b,a
    out=[]
    for v in range(4):
        if cap(a|(1<<v))==15:
            n=(1<<u)|(1<<r); z=cap(b|(1<<v))
            out.append((r,v,z,n) if rim else (v,r,n,z))
    return sum(bits[idx[s]] for s in out)
C=lift(lambda i:step(i,False)); R=lift(lambda i:step(i,True))
W=T(sum(bits[j] for j,(v,s,c,e) in enumerate(S)
        if (u,r)==(v,s) and c&a==c and e&b==e) for u,r,a,b in S)
add=[T(bits[idx[u,r,cap(a|k),b]] for u,r,a,b in S) for k in range(16)]
E=[]; t=T(bits); power={}
while (min(len(E),4),t.r) not in power:
    power[min(len(E),4),t.r]=len(E)
    E.append(compose(compose(t,C),W)); t=compose(t,R)
assert len(E)==8 and power[4,t.r]==4 and all(e.r==E[4].r for e in E[4:])
E=E[:5]

# Start only from actual strip terminals: no path templates, no unequal-
# endpoint templates, and no tables imported from the earlier closure.
A=[[] for _ in E]
back={t:('terminal',p) for p,t in enumerate(E)}
two=tuple(product(range(4),repeat=2))
@lru_cache(maxsize=95000)
def row(i,op,ts):
    if op=='join': return image(ts[1],ts[0].r[i])
    u=S[i][0]; result=0
    for v,h in two:
        if op=='tri-hub' and u==v: continue
        H=add[1<<h]; ends=cm[u]|cm[v]
        first=image(ts[0],add[(1<<v)|(1<<h)].r[i])
        if op=='tri-hub':
            # All three corners must be different.
            last=image(ts[1],image(H,first&~ends))&cm[v]
        else:
            if u!=v:
                # The two endpoints already contribute two colors. At
                # least one intermediate must lie outside their palette.
                mid=image(ts[1],image(H,first&~ends))
                mid|=image(ts[1],image(H,first&ends))&~ends
            else:
                # Need two distinct intermediate colors, both unlike u.
                mid=0
                for c in range(4):
                    if c!=u:
                        mid|=image(ts[1],image(H,first&cm[c]))&~(cm[u]|cm[c])
            last=image(ts[2],image(H,mid))&cm[v]
        result|=image(add[(1<<u)|(1<<h)],last)
    return image(W,result)

class Box:
    def __init__(self,t,kids=()):
        self.t,self.kids=t,kids
        self.n=sum(b.n for b in kids) if kids else 1
        self.w=weight(t)
def compress(L):
    L=[x for j,x in enumerate(L) if not any(k!=j and subset(y,x) and
       (not subset(x,y) or k<j) for k,y in enumerate(L))]
    pool={j:Box(t) for j,t in enumerate(L)}; heap=[]
    def pair(j,k):
        x,y=pool[j],pool[k]
        common=sum((x.t.r[i]&y.t.r[i]).bit_count()*len(o) for i,o in orbits.items())
        heappush(heap,(-common/max(x.w,y.w,1),abs(x.n-y.n),j,k))
    for k in pool:
        for j in range(k): pair(j,k)
    k=len(pool)
    while len(pool)>1:
        while True:
            _,_,j,l=heappop(heap)
            if j in pool and l in pool: break
        x,y=pool.pop(j),pool.pop(l)
        pool[k]=Box(T(a&b for a,b in zip(x.t.r,y.t.r)),(x,y))
        for j in pool:
            if j!=k: pair(j,k)
        k+=1
    return next(iter(pool.values()))

def run(G,op,verify=False):
    arity=3 if op=='long-hub' else 2
    checks=new=0
    def box(k,B):
        nonlocal checks,new
        if monotonic()-clock>265: raise TimeoutError
        ts=tuple(b.t for b in B); choices=A[k]
        for i in reps:
            if not choices: break
            v=row(i,op,ts)
            choices=[x for x in choices if x.r[i]&~v==0]
        if choices:
            n=1
            for b in B: n*=b.n
            checks+=n
            return
        j=max(range(arity),key=lambda j:B[j].n)
        if B[j].kids:
            for child in B[j].kids: box(k,B[:j]+(child,)+B[j+1:])
            return
        assert not verify, ("not closed",op,k,[back[t][0] for t in ts])
        x=lift(lambda i:row(i,op,ts))
        A[k][:]=[y for y in A[k] if not subset(x,y)]
        A[k].append(x); back[x]=(op,k,ts)
        new+=1; checks+=1
    for ps in product(range(5),repeat=arity):
        box(min(sum(ps),4),tuple(G[p] for p in ps))
    assert checks==sum(g.n for g in G)**arity
    return checks,new

try:
    ops=('join','tri-hub','long-hub')
    for depth in range(30):
        G=[compress([E[p]]+A[p]) for p in range(5)]
        result=[run(G,op) for op in ops]
        print("round",depth,"widths",list(map(len,A)),"new",[n for _,n in result],
              "seconds",round(monotonic()-clock,2),flush=True)
        if not any(n for _,n in result): break
    else: raise RuntimeError("no fixed point")
    # Canonical certificate fingerprint: each row is 50 little-endian bytes;
    # lexicographically sort the 20,000-byte tables in each progress class.
    fingerprints=[]
    for L in A:
        enc=sorted(b''.join(r.to_bytes(50,'little') for r in t.r) for t in L)
        fingerprints.append(sha256(b''.join(enc)).hexdigest())
    print("SHA256 by progress",fingerprints,flush=True)
    # Frozen recheck in reverse operator order. Check root diagonals without
    # palette representatives and without using the earlier trace routine.
    G=[compress([E[p]]+A[p]) for p in range(5)]
    print("frozen inclusions",[(op,run(G,op,True)[0]) for op in reversed(ops)],flush=True)
    roots=[]
    for p,L in enumerate(A):
        for t in L:
            for q,e in enumerate(E):
                if p+q<3: continue
                count=sum(bool(image(e,t.r[i])&bits[i]) for i in range(400))
                roots.append((p+q,count))
    for cut in (3,4):
        v=[n for l,n in roots if l>=cut]
        print("root rim >=",cut,":",len(v),"closures, diagonal range",min(v),max(v))
        assert min(v)>0
except TimeoutError:
    print("time budget at depth",depth,"partial widths",list(map(len,A)))
```
