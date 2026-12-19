```python
from itertools import permutations, product
from functools import lru_cache, reduce
from collections import Counter
from time import monotonic

start=monotonic()
def sat(a): return 15 if a.bit_count()>=3 else a
S=[(u,r,a,b) for u,r,a,b in product(range(4),range(4),range(1,16),range(1,16))
   if a==sat(a) and b==sat(b) and a>>r&1 and b>>u&1]
ix={s:i for i,s in enumerate(S)}
bits=[1<<i for i in range(len(S))]
cm=[sum(bits[i] for i,s in enumerate(S) if s[0]==c) for c in range(4)]
class T:
    def __init__(self,rows): self.rows=tuple(rows)
@lru_cache(maxsize=90000)
def im(t,m):
    z=0
    while m:
        p=m&-m
        z|=t.rows[p.bit_length()-1]
        m-=p
    return z
P=[]
for p in permutations(range(4)):
    q=[sum(1<<p[c] for c in range(4) if m>>c&1) for m in range(16)]
    P.append(T(bits[ix[p[u],p[r],q[a],q[b]]] for u,r,a,b in S))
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
    if c: return sum(bits[ix[v,r,(1<<u)|(1<<r),sat(b|(1<<v))]]
                     for v in range(4) if sat(a|(1<<v))==15)
    return sum(bits[ix[u,v,sat(a|(1<<v)),(1<<u)|(1<<r)]]
               for v in range(4) if sat(b|(1<<v))==15)
R=lift(lambda i:move(i,0)); C=lift(lambda i:move(i,1))
I=T(bits)
add=[T(bits[ix[u,r,sat(a|k),b]] for u,r,a,b in S) for k in range(16)]
W=T(sum(bits[j] for j,(v,s,c,e) in enumerate(S) if (u,r)==(v,s) and c&a==c and e&b==e)
    for u,r,a,b in S)
def down(t): return mul(t,W)
def face(ts,hub):
    def row(i):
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
    return lift(row)
def size(t): return sum(t.rows[i].bit_count()*len(o) for i,o in orb.items())
def le(t,w): return all(t.rows[i]&~w.rows[i]==0 for i in orb)
def trace(t,w): return sum(len(o) for i,o in orb.items() if im(w,t.rows[i])&bits[i])

term=[]; t=I; powers={}
while (min(len(term),4),t.rows) not in powers:
    powers[min(len(term),4),t.rows]=len(term)
    term.append(down(mul(t,C)))
    t=mul(t,R)
assert all(t.rows==term[4].rows for t in term[4:])
E=term[:5]
# Find minimal guarantees of all paths with at least two core advances;
# don't intersect incompatible witnesses. Store a realizing word for each.
F=[[] for _ in E]; queue=[]
def insert(k,t,word):
    L=F[k]
    if any(le(x,t) for x,_ in L): return
    L[:]=[(x,w) for x,w in L if not le(t,x)]
    L.append((t,word)); queue.append((k,t,word))
for p,q in product(range(5),repeat=2):
    insert(min(4,p+q),mul(E[p],E[q]),(p,q))
head=0
while head<len(queue):
    k,t,word=queue[head]; head+=1
    if not any(t is x for x,_ in F[k]): continue
    for q in range(5): insert(min(4,k+q),mul(t,E[q]),word+(q,))
print("path minima",list(map(len,F)),"insertions",head,
      "min root trace",min((trace(t,E[q]),p,q,word) for p,L in enumerate(F)
                           for t,word in L for q in range(5) if p+q>=4),flush=True)

# Look for a single realizable path relation contained in each face
# relation, first on leaves; then test nesting on the selected substitutes.
# A common intersection alone need not contain any realizable path.
for L in F: L.sort(key=lambda tw:(size(tw[0]),tw[1]))
chosen=[{} for _ in E]
def substitute(ps,ts,hub,desc):
    p=min(4,sum(ps)); w=face(ts,hub)
    for x,word in F[p]:
        if le(x,w):
            chosen[p].setdefault(word,(x,desc))
            return True
    return False
for hub,n in [(False,2),(True,3),(True,4)]:
    fails=[]
    for ps in product(range(5),repeat=n):
        if not substitute(ps,[E[p] for p in ps],hub,('leaf',hub,ps)): fails.append(ps)
    print("leaf arity",n,"of",5**n,"uncovered",len(fails),fails[:12],
          "chosen by progress",list(map(len,chosen)),flush=True)

# Re-test closure under one nonterminal in every child slot, then
# genuinely branching tuples. These are lower-bound tests, not UNSAT tests.
pool=[(p,x,word) for p,L in enumerate(chosen) for word,(x,_) in L.items()]
ends=[(p,E[p],(p,)) for p in range(5)]
print("initial witness words",[(p,[word for word in L]) for p,L in enumerate(chosen)],flush=True)
for label,sets in [('FEE',(pool,ends,ends)),('EFE',(ends,pool,ends)),
                   ('EEF',(ends,ends,pool)),('FFF',(pool,pool,pool))]:
    ok=0; fails=[]; bad=0; complete=True
    for tag in product(*sets):
        ps,ts,words=zip(*tag)
        if substitute(ps,ts,True,(label,words)): ok+=1
        else:
            bad+=1
            if len(fails)<5: fails.append(words)
        if monotonic()-start>235:
            complete=False; break
    print(label,"covered",ok,"uncovered",bad,"complete",complete,"examples",fails,
          "witness counts",list(map(len,chosen)),"sec",round(monotonic()-start,1),flush=True)
    if not complete: break
```
