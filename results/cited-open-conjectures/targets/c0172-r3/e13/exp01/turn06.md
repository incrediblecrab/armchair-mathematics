```python
from itertools import product, permutations
from functools import lru_cache
from collections import Counter
from time import monotonic

start=monotonic()
def sat(m): return 15 if m.bit_count()>=3 else m
S=[(u,r,a,b) for u,r,a,b in product(range(4),range(4),range(1,16),range(1,16))
   if a==sat(a) and b==sat(b) and a>>r&1 and b>>u&1]
ix={s:i for i,s in enumerate(S)}
bit=[1<<i for i in range(len(S))]
cm=[sum(bit[i] for i,s in enumerate(S) if s[0]==c) for c in range(4)]
class T:
    def __init__(self,rows): self.rows=tuple(rows)
@lru_cache(maxsize=100000)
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
Q=[[(x,w) for x,w in L if len(w)==2 or p==1] for p,L in enumerate(F)]
print("all path minima",list(map(len,F)),"induction target",list(map(len,Q)),
      "minimum root trace",min(trace(t,E[q]) for p,L in enumerate(Q)
                               for t,_ in L for q in range(5) if p+q>=4),flush=True)

# For an arbitrary hub face keep its first, second, third and last corner.
# Its first two sides are single children. The rest is a concatenation of
# one or more children, with no fictitious chord and no hub help at skipped
# corners. Once each child guarantees a path, this tail guarantees a path.
def facerow(i,ts):
    hub=len(ts)==3
    u=S[i][0]; ans=0
    for v in range(4):
        for h in (range(4) if hub else [-1]):
            hb=(1<<h) if hub else 0
            dp={(1<<u) if hub else 15:add[(1<<v)|hb].rows[i]}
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

# Cluster only within one progress/interface type. An intersection certifies
# a whole Cartesian box only if one complete target relation is contained.
# On failure split; failed intersections are never graph counterexamples.
class Box:
    def __init__(self,t,word=None,left=None,right=None):
        self.t,self.word,self.left,self.right=t,word,left,right
        self.n=1 if left is None else left.n+right.n
        self.sz=size(t)
def tree(L):
    L=[(t,w) for j,(t,w) in enumerate(L) if not any(
       k!=j and le(x,t) and (not le(t,x) or k<j) for k,(x,_) in enumerate(L))]
    a=[Box(t,w) for t,w in L]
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
    return a[0]
small=[tree([(E[p],(p,))]+Q[p]) for p in range(5)]
tail=[tree([(E[p],(p,))]+F[p]) for p in range(5)]
print("undominated input widths", [x.n for x in small],[x.n for x in tail],flush=True)
rows=sorted(orb,key=lambda i:(S[i][2].bit_count()+S[i][3].bit_count(),i))
stats=Counter(); fails=[]; fixes=Counter()
def check(k,box):
    if monotonic()-start>260: raise TimeoutError
    stats["boxes"]+=1
    choices=Q[k]
    ts=tuple(b.t for b in box)
    computed={}
    for i in rows:
        y=facerow(i,ts); computed[i]=y
        choices=[(x,w) for x,w in choices if x.rows[i]&~y==0]
        if not choices: break
    if choices:
        n=1
        for b in box: n*=b.n
        stats["certified leaf tuples"]+=n
        return
    j=max(range(len(box)),key=lambda j:box[j].n)
    if box[j].n==1:
        stats["uncovered leaf tuples"]+=1
        if len(fails)<12:
            for i in rows:
                if i not in computed: computed[i]=facerow(i,ts)
            extras=[w for x,w in F[k] if all(x.rows[i]&~computed[i]==0 for i in rows)]
            fails.append((k,tuple(b.word for b in box),extras[:5]))
        return
    for child in (box[j].left,box[j].right):
        check(k,box[:j]+(child,)+box[j+1:])
try:
    for label,groups in [('triangle',(small,small)),('arbitrary hub',(small,small,tail))]:
        stats.clear(); fails.clear()
        for p in range(5):
            for rest in product(range(5),repeat=len(groups)-1):
                ps=(p,)+rest
                check(min(4,sum(ps)),tuple(g[q] for g,q in zip(groups,ps)))
            print(label,"first progress <=",p,dict(stats),"examples",fails[:4],
                  "sec",round(monotonic()-start,1),flush=True)
        print(label,"all uncovered examples retained",fails,flush=True)
except TimeoutError:
    print("time budget at",label,ps,dict(stats),"examples",fails,flush=True)
```
