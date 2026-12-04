```python
from itertools import product, permutations
from functools import lru_cache
from collections import Counter
from time import monotonic

clock = monotonic()
def cap(a): return 15 if a.bit_count() >= 3 else a
S = [(u,r,a,b) for u,r,a,b in product(range(4),range(4),range(1,16),range(1,16))
     if a==cap(a) and b==cap(b) and a>>r&1 and b>>u&1]
ix = {s:i for i,s in enumerate(S)}
bit = [1<<i for i in range(len(S))]
cm = [sum(bit[i] for i,s in enumerate(S) if s[0]==c) for c in range(4)]
class T:
    def __init__(self, rows): self.rows = tuple(rows)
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
    if c: return sum(bit[ix[v,r,(1<<u)|(1<<r),cap(b|(1<<v))]]
                     for v in range(4) if cap(a|(1<<v))==15)
    return sum(bit[ix[u,v,cap(a|(1<<v)),(1<<u)|(1<<r)]]
               for v in range(4) if cap(b|(1<<v))==15)
C=lift(lambda i:move(i,1)); R=lift(lambda i:move(i,0)); I=T(bit)
W=T(sum(bit[j] for j,(v,s,c,e) in enumerate(S) if (u,r)==(v,s) and c&a==c and e&b==e)
    for u,r,a,b in S)
add=[T(bit[ix[u,r,cap(a|k),b]] for u,r,a,b in S) for k in range(16)]
def le(t,w): return all(t.rows[i]&~w.rows[i]==0 for i in orb)
def size(t): return sum(t.rows[i].bit_count()*len(o) for i,o in orb.items())
def trace(t,w): return sum(len(o) for i,o in orb.items() if im(w,t.rows[i])&bit[i])

E=[]; t=I; powers={}
while (min(len(E),4),t.rows) not in powers:
    powers[min(len(E),4),t.rows]=len(E)
    E.append(mul(mul(t,C),W)); t=mul(t,R)
assert len(E)==8 and all(t.rows==E[4].rows for t in E[4:])
E=E[:5]
names={t:('edge',p) for p,t in enumerate(E)}
F=[[] for _ in E]; queue=[]
def insert(k,t,word):
    L=F[k]
    if any(le(x,t) for x in L): return
    L[:]=[x for x in L if not le(t,x)]
    L.append(t); names[t]=word; queue.append((k,t))
for p,q in product(range(5),repeat=2): insert(min(4,p+q),mul(E[p],E[q]),(p,q))
for k,t in queue:
    if t in F[k]:
        for q in range(5): insert(min(4,k+q),mul(t,E[q]),names[t]+(q,))
assert list(map(len,F))==[2,8,19,30,48]

# Keep an actual derived table when path substitution fails, rather than
# shrinking it to a guessed endpoint restriction. Records refer to complete
# child tables, not to an intersection used to accelerate a box test.
A=[L.copy() for L in F]
bp={}
def record(k,t,op,children):
    assert not any(le(x,t) for x in A[k])
    dropped=sum(le(t,x) for x in A[k])
    A[k][:]=[x for x in A[k] if not le(t,x)]
    A[k].append(t)
    names[t]=('derived',len(bp))
    bp[t]=(k,op,children)
    return dropped

class Box:
    def __init__(self,t,left=None,right=None):
        self.t,self.left,self.right=t,left,right
        self.n=1 if left is None else left.n+right.n
        self.sz=size(t)
def compressed(L):
    L=[t for j,t in enumerate(L) if not any(k!=j and le(x,t) and (not le(t,x) or k<j)
                                         for k,x in enumerate(L))]
    pool={j:Box(t) for j,t in enumerate(L)}
    import heapq
    heap=[]
    def pair(j,k):
        x,y=pool[j],pool[k]
        z=sum((x.t.rows[i]&y.t.rows[i]).bit_count()*len(o) for i,o in orb.items())
        heapq.heappush(heap,(-z/max(x.sz,y.sz,1),abs(x.n-y.n),j,k))
    for k in pool:
        for j in range(k): pair(j,k)
    k=len(pool)
    while len(pool)>1:
        while True:
            _,_,j,l=heapq.heappop(heap)
            if j in pool and l in pool: break
        x,y=pool.pop(j),pool.pop(l)
        pool[k]=Box(T(a&b for a,b in zip(x.t.rows,y.t.rows)),x,y)
        for j in pool:
            if j!=k: pair(j,k)
        k+=1
    return next(iter(pool.values()))

rain={(u,a,v):sum(cm[b] for b in range(4) if len({u,a,b,v})>=3)
      for u,a,v in product(range(4),repeat=3)}
@lru_cache(maxsize=60000)
def row(i,ts,op):
    if op=='concat': return im(ts[1],ts[0].rows[i])
    u=S[i][0]; ans=0
    for v,h in product(range(4),repeat=2):
        if op=='hub3' and v==u: continue
        hb=1<<h
        m=ts[0].rows[add[(1<<v)|hb].rows[i].bit_length()-1]
        if op=='hub3':
            m &= ~(cm[u]|cm[v])
            y=im(ts[1],im(add[hb],m))&cm[v]
        else:
            y=0
            for a in range(4):
                z=im(ts[1],im(add[hb],m&cm[a]))&rain[u,a,v]
                y |= im(ts[2],im(add[hb],z))&cm[v]
        ans |= im(add[(1<<u)|hb],y)
    return im(W,ans)

rows=sorted(orb,key=lambda i:(S[i][2].bit_count()+S[i][3].bit_count(),i))
def runop(G,op):
    arity=3 if op=='hub4+' else 2
    stats=Counter()
    def check(k,box):
        if monotonic()-clock>260: raise TimeoutError
        ts=tuple(b.t for b in box)
        stats['boxes']+=1
        choices=A[k]
        calculated={}
        for i in rows:
            y=row(i,ts,op); calculated[i]=y
            choices=[x for x in choices if x.rows[i]&~y==0]
            if not choices: break
        if choices:
            n=1
            for b in box: n*=b.n
            stats['covered']+=n
            return
        j=max(range(len(box)),key=lambda j:box[j].n)
        if box[j].n>1:
            for b in (box[j].left,box[j].right): check(k,box[:j]+(b,)+box[j+1:])
            return
        t=lift(lambda i:calculated[i] if i in calculated else row(i,ts,op))
        traces=[(trace(t,E[q]),q) for q in range(5) if k+q>=3]
        if min(traces)[0]==0:
            print("ROOT-UNSAFE LOWER BOUND",k,op,[names[x] for x in ts],traces,
                  "not an original-graph counterexample",flush=True)
            raise ArithmeticError
        stats['supersets removed']+=record(k,t,op,ts)
        stats['new']+=1
        stats['covered']+=1
    for ps in product(range(5),repeat=arity):
        check(min(4,sum(ps)),tuple(G[p] for p in ps))
    assert stats['covered']==sum(g.n for g in G)**arity
    return stats

try:
    for it in range(20):
        G=[compressed([E[p]]+A[p]) for p in range(5)]
        print("round",it,"targets",list(map(len,A)),"input widths",[g.n for g in G],flush=True)
        changed=False
        for op in ('hub3','concat','hub4+'):
            s=runop(G,op)
            changed |= bool(s['new'])
            print(op,dict(s),"elapsed",round(monotonic()-clock,2),flush=True)
        if not changed:
            print("CLOSED including triangular hub links")
            for cutoff in (3,4):
                traces=[trace(t,E[q]) for p,L in enumerate(A) for t in L for q in range(5) if p+q>=cutoff]
                print("rim >=",cutoff,"root checks",len(traces),"range",min(traces),max(traces))
            print("surviving derived targets by progress and provenance",
                  [dict(Counter(bp[t][1] for t in L if t in bp)) for L in A])
            break
    else:
        print("iteration cutoff; not a closure")
except (TimeoutError,ArithmeticError) as err:
    print("stopped",type(err).__name__,it,op,"widths",list(map(len,A)),
          "derived backpointers",len(bp),flush=True)
```
