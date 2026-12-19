```python
from itertools import product, permutations
from functools import lru_cache
from collections import Counter
from time import monotonic

clock=monotonic()
def sat(a): return 15 if a.bit_count()>=3 else a
S=[(u,r,a,b) for u,r,a,b in product(range(4),range(4),range(1,16),range(1,16))
   if a==sat(a) and b==sat(b) and a>>r&1 and b>>u&1]
ix={s:i for i,s in enumerate(S)}
bit=[1<<i for i in range(len(S))]
cm=[sum(bit[i] for i,s in enumerate(S) if s[0]==c) for c in range(4)]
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
assert all(t.rows==E[4].rows for t in E[4:])
E=E[:5]
F=[[] for _ in E]; queue=[]
def insert(k,t,word):
    L=F[k]
    if any(le(x,t) for x,_ in L): return
    L[:]=[(x,w) for x,w in L if not le(t,x)]
    L.append((t,word)); queue.append((k,t,word))
for p,q in product(range(5),repeat=2): insert(min(4,p+q),mul(E[p],E[q]),(p,q))
for k,t,w in queue:
    if any(t is x for x,_ in F[k]):
        for q in range(5): insert(min(4,k+q),mul(t,E[q]),w+(q,))
for L in F: L.sort(key=lambda tw:(len(tw[1]),size(tw[0]),tw[1]))

# Candidate additional lower bounds, tailored to a triangular hub link:
# its first and last core colors must differ. Reject any template whose
# trace fails for even a single eligible root terminal, including rim 3.
D=[[] for _ in E]
rejected=Counter()
for p,L in enumerate(F):
    for x,w in L:
        y=lift(lambda i:x.rows[i]&~cm[S[i][0]])
        if min(trace(y,E[q]) for q in range(5) if p+q>=3)==0:
            rejected[p]+=1
        elif not any(y.rows==z.rows for z,_ in D[p]):
            D[p].append((y,('neq',)+w))
print("root-safe unequal-endpoint templates",list(map(len,D)),"rejected",dict(rejected),flush=True)

class Box:
    def __init__(self,t,w=None,left=None,right=None):
        self.t,self.w,self.left,self.right=t,w,left,right
        self.n=1 if left is None else left.n+right.n
        self.sz=size(t)
def compressed(L):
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

@lru_cache(maxsize=60000)
def row(i,ts,op):
    if op=='concat': return im(ts[1],ts[0].rows[i])
    u=S[i][0]; ans=0
    if op=='hub3':
        # No hub demand can be met except on a rainbow triangle.
        for v in range(4):
            if v==u: continue
            for h in range(4):
                hb=1<<h
                m=ts[0].rows[add[(1<<v)|hb].rows[i].bit_length()-1]&~(cm[u]|cm[v])
                y=im(ts[1],im(add[hb],m))&cm[v]
                ans|=im(add[(1<<u)|hb],y)
    else:
        for v,h in product(range(4),repeat=2):
            hb=1<<h
            m=ts[0].rows[add[(1<<v)|hb].rows[i].bit_length()-1]
            for a in range(4):
                z=im(ts[1],im(add[hb],m&cm[a]))
                ok=sum(cm[b] for b in range(4) if len({u,a,b,v})>=3)
                y=im(ts[2],im(add[hb],z&ok))&cm[v]
                ans|=im(add[(1<<u)|hb],y)
    return im(W,ans)

rows=sorted(orb,key=lambda i:(S[i][2].bit_count()+S[i][3].bit_count(),i))
A=[L.copy() for L in F]
try:
    for it in range(12):
        G=[compressed([(E[p],(p,))]+A[p]) for p in range(5)]
        print("round",it,"input widths",[g.n for g in G],flush=True)
        changed=False; any_miss=False
        for op in ('hub3','concat','hub4+'):
            arity=3 if op=='hub4+' else 2
            stats=Counter(); misses=[]
            def check(k,box):
                global changed,any_miss
                if monotonic()-clock>260: raise TimeoutError
                stats['boxes']+=1
                ts=tuple(b.t for b in box)
                out={}
                def witness(pool):
                    for i in rows:
                        if i not in out: out[i]=row(i,ts,op)
                        pool=[(x,w) for x,w in pool if x.rows[i]&~out[i]==0]
                        if not pool: return None
                    return pool[0]
                z=witness(A[k])
                if z is None and all(b.n==1 for b in box):
                    z=witness(D[k])
                    if z:
                        A[k].append(z)
                        stats['new templates']+=1
                        changed=True
                if z:
                    n=1
                    for b in box: n*=b.n
                    stats['certified']+=n
                    return
                j=max(range(len(box)),key=lambda j:box[j].n)
                if box[j].n==1:
                    stats['uncovered']+=1
                    any_miss=True
                    if len(misses)<4:
                        t=lift(lambda i:row(i,ts,op))
                        misses.append((k,tuple(b.w for b in box),size(t),
                                       min(trace(t,E[q]) for q in range(5) if k+q>=3)))
                    return
                for b in (box[j].left,box[j].right): check(k,box[:j]+(b,)+box[j+1:])
            for ps in product(range(5),repeat=arity):
                check(min(4,sum(ps)),tuple(G[p] for p in ps))
            assert stats['certified']+stats['uncovered']==sum(g.n for g in G)**arity
            print(op,dict(stats),"misses (type, child words, size, min root trace)",misses,
                  "sec",round(monotonic()-clock,2),flush=True)
        if not changed or any_miss: break
    print("extra targets used",[[w for x,w in A[p][len(F[p]):]] for p in range(5)],flush=True)
except TimeoutError:
    print("time limit",it,op,ps,dict(stats),flush=True)
```
