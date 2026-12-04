```python
from itertools import permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic

clock = monotonic()
def sat(a): return 15 if a.bit_count() >= 3 else a
S = [(u,r,a,b) for u,r,a,b in product(range(4),range(4),range(1,16),range(1,16))
     if a==sat(a) and b==sat(b) and a>>r&1 and b>>u&1]
ix = {s:i for i,s in enumerate(S)}
bit = [1<<i for i in range(len(S))]
assert len(S)==400
cm = [sum(bit[i] for i,s in enumerate(S) if s[0]==c) for c in range(4)]
class T:
    def __init__(self,rows): self.rows=tuple(rows)
@lru_cache(maxsize=125000)
def im(t,m):
    z=0
    while m:
        p=m&-m; z|=t.rows[p.bit_length()-1]; m-=p
    return z
P=[]
for p in permutations(range(4)):
    pm=[sum(1<<p[c] for c in range(4) if a>>c&1) for a in range(16)]
    P.append(T(bit[ix[p[u],p[r],pm[a],pm[b]]] for u,r,a,b in S))
orb={}; used=set()
for i in range(len(S)):
    if i not in used:
        orb[i]={p.rows[i].bit_length()-1:p for p in P}
        used.update(orb[i])
def lift(f):
    rows=[0]*400
    for i,oo in orb.items():
        m=f(i)
        for j,p in oo.items(): rows[j]=im(p,m)
    return T(rows)
def mul(t,w): return lift(lambda i:im(w,t.rows[i]))
def move(i,c):
    u,r,a,b=S[i]
    if c: return sum(bit[ix[v,r,(1<<u)|(1<<r),sat(b|(1<<v))]]
                     for v in range(4) if sat(a|(1<<v))==15)
    return sum(bit[ix[u,v,sat(a|(1<<v)),(1<<u)|(1<<r)]]
               for v in range(4) if sat(b|(1<<v))==15)
C=lift(lambda i:move(i,1)); R=lift(lambda i:move(i,0)); I=T(bit)
W=T(sum(bit[j] for j,(v,s,c,e) in enumerate(S) if (u,r)==(v,s) and c&a==c and e&b==e)
    for u,r,a,b in S)
add=[T(bit[ix[u,r,sat(a|k),b]] for u,r,a,b in S) for k in range(16)]
def le(t,w): return all(t.rows[i]&~w.rows[i]==0 for i in orb)
def size(t): return sum(t.rows[i].bit_count()*len(o) for i,o in orb.items())
def trace(t,w): return sum(len(o) for i,o in orb.items() if im(w,t.rows[i])&bit[i])

E=[]; t=I; powers={}
while (min(len(E),4),t.rows) not in powers:
    powers[min(len(E),4),t.rows]=len(E)
    E.append(mul(mul(t,C),W)); t=mul(t,R)
print("R-power cycle",len(E),"->",powers[min(len(E),4),t.rows])
assert all(t.rows==E[4].rows for t in E[4:])
E=E[:5]
F=[[] for _ in E]; queue=[]
def insert(k,t,word):
    L=F[k]
    if any(le(x,t) for x,_ in L): return
    L[:]=[(x,w) for x,w in L if not le(t,x)]
    L.append((t,word)); queue.append((k,t,word))
for p,q in product(range(5),repeat=2): insert(min(4,p+q),mul(E[p],E[q]),(p,q))
for k,t,word in queue:
    if any(t is x for x,_ in F[k]):
        for q in range(5): insert(min(4,k+q),mul(t,E[q]),word+(q,))
for L in F: L.sort(key=lambda tw:(len(tw[1]),size(tw[0]),tw[1]))
for cutoff in (3,4):
    a=[(trace(t,E[q]),p,q,w) for p,L in enumerate(F) for t,w in L
       for q in range(5) if p+q>=cutoff]
    print("root with rim >=",cutoff,"checks",len(a),"min",min(a),"max",max(a)[0])
print("path minima",list(map(len,F)))

# Nontrivial faces guarantee a path with >=2 advances. A sequence of
# remaining sides guarantees a nonempty path, possibly a single terminal.
# Discarding a containing input is allowed only at fixed progress.
class Box:
    def __init__(self,t,w=None,left=None,right=None):
        self.t,self.w,self.left,self.right=t,w,left,right
        self.n=1 if left is None else left.n+right.n
        self.sz=size(t)
def compressed(L):
    L=[(t,w) for j,(t,w) in enumerate(L) if not any(
       k!=j and le(x,t) and (not le(t,x) or k<j) for k,(x,_) in enumerate(L))]
    a=[Box(t,w) for t,w in L]
    leaves=a.copy()
    while len(a)>1:
        def score(jk):
            j,k=jk
            x,y=a[j],a[k]
            z=sum((x.t.rows[i]&y.t.rows[i]).bit_count()*len(o) for i,o in orb.items())
            return (z/max(x.sz,y.sz,1),-abs(x.n-y.n))
        j,k=max(((j,k) for k in range(len(a)) for j in range(k)),key=score)
        x,y=a[j],a[k]
        m=T(v&w for v,w in zip(x.t.rows,y.t.rows))
        a.pop(k); a.pop(j); a.append(Box(m,left=x,right=y))
    return a[0],leaves
groups=[compressed([(E[p],(p,))]+F[p]) for p in range(5)]
G=[g for g,_ in groups]; leaves=[a for _,a in groups]

# Triangle face: ignoring its chord is sufficient. This also verifies
# the arbitrary-length concatenation used for the tail of a large hub.
num=0
for p,q in product(range(5),repeat=2):
    k=min(4,p+q)
    for a,b in product(leaves[p],leaves[q]):
        w=mul(a.t,b.t)
        assert any(le(x,w) for x,_ in F[k]), (p,q,a.w,b.w)
        num+=1
print("nonempty path widths",[g.n for g in G],"triangle/tail joins",num,
      "sec",round(monotonic()-clock,2),flush=True)

# Choose u, two intermediate corners, and v of a length>=4 link in order.
# The first two intervals are single sides; the last may concatenate sides.
# Keep the real edge uv and the four actual spokes to the hub. Ignore hub
# edges to skipped corners. At length 3 use all three corners instead.
@lru_cache(maxsize=45000)
def row(i,ts):
    u=S[i][0]; ans=0
    for v,h in product(range(4),repeat=2):
        hb=1<<h
        dp={1<<u:add[(1<<v)|hb].rows[i]}
        for t in ts[:-1]:
            nd={}
            for seen,m in dp.items():
                y=im(t,m)
                if seen==15:
                    nd[15]=nd.get(15,0)|im(add[hb],y)
                else:
                    for c,mask in enumerate(cm):
                        part=y&mask
                        if part:
                            k=sat(seen|(1<<c))
                            nd[k]=nd.get(k,0)|im(add[hb],part)
            dp=nd
        for seen,m in dp.items():
            if sat(seen|(1<<v))==15:
                ans|=im(add[(1<<u)|hb],im(ts[-1],m)&cm[v])
    return im(W,ans)

rows=sorted(orb,key=lambda i:(S[i][2].bit_count()+S[i][3].bit_count(),i))
stats=Counter(); fails=[]; chosen=Counter()
def check(k,box):
    if monotonic()-clock>265: raise TimeoutError
    stats["boxes"]+=1
    choices=F[k]
    ts=tuple(b.t for b in box)
    for i in rows:
        y=row(i,ts)
        choices=[(x,w) for x,w in choices if x.rows[i]&~y==0]
        if not choices: break
    if choices:
        n=1
        for b in box: n*=b.n
        stats["covered"]+=n
        chosen[k,choices[0][1]]+=n
        return
    j=max(range(len(box)),key=lambda j:box[j].n)
    if box[j].n==1:
        stats["uncovered"]+=1
        if len(fails)<12: fails.append((k,tuple(b.w for b in box)))
        return
    for b in (box[j].left,box[j].right): check(k,box[:j]+(b,)+box[j+1:])
try:
    for arity in (3,2):
        stats.clear(); fails.clear(); chosen.clear()
        for p in range(5):
            for rest in product(range(5),repeat=arity-1):
                ps=(p,)+rest
                check(min(4,sum(ps)),tuple(G[q] for q in ps))
            print("hub intervals",arity,"first progress <=",p,dict(stats),
                  "seconds",round(monotonic()-clock,2),"misses",fails[:4],flush=True)
        assert stats["covered"]+stats["uncovered"]==sum(g.n for g in G)**arity
        print("FINAL hub intervals",arity,"selected target counts",
              [sum(k==p for k,w in chosen) for p in range(5)],"misses",fails,flush=True)
except TimeoutError:
    print("TIME at",arity,ps,dict(stats),"misses",fails,flush=True)
```
