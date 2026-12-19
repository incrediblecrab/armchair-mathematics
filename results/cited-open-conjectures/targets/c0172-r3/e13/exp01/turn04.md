```python
from itertools import permutations, product
from functools import lru_cache, reduce
from time import monotonic
from collections import Counter

clock=monotonic()
def sat(a): return 15 if a.bit_count()>=3 else a
S=[(u,r,a,b) for u,r,a,b in product(range(4),range(4),range(1,16),range(1,16))
   if a==sat(a) and b==sat(b) and a>>r&1 and b>>u&1]
ix={s:i for i,s in enumerate(S)}
bit=[1<<i for i in range(len(S))]
cm=[sum(bit[i] for i,s in enumerate(S) if s[0]==c) for c in range(4)]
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
    P.append(T(bit[ix[p[u],p[r],q[a],q[b]]] for u,r,a,b in S))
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
R=lift(lambda i:move(i,0)); C=lift(lambda i:move(i,1))
I=T(bit)
add=[T(bit[ix[u,r,sat(a|k),b]] for u,r,a,b in S) for k in range(16)]
W=T(sum(bit[j] for j,(v,s,c,e) in enumerate(S) if (u,r)==(v,s) and c&a==c and e&b==e)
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
def meet(t,w): return T(a&b for a,b in zip(t.rows,w.rows))
def size(t): return sum(t.rows[i].bit_count()*len(o) for i,o in orb.items())
def tr(t,w): return sum(len(o) for i,o in orb.items() if im(w,t.rows[i])&bit[i])
def root(F,term):
    return min((tr(t,w),p,k) for p,t in F.items() for k,w in enumerate(term) if p+k>=4)
term=[]; t=I; powers={}
while (min(len(term),4),t.rows) not in powers:
    powers[min(len(term),4),t.rows]=len(term)
    term.append(down(mul(t,C)))
    t=mul(t,R)
E={p:reduce(meet,(w for k,w in enumerate(term) if min(k,4)==p)) for p in range(5)}
print("terminal sizes",list(map(size,term)),"by progress",list(map(size,E.values())),flush=True)
def generate(types,old=None):
    F={} if old is None else old.copy()
    num=Counter()
    for n in (2,3):
        for tagged in product(types,repeat=n):
            ps,ts=zip(*tagged)
            k=min(sum(ps),4)
            if k in F and not any(F[k].rows): continue
            w=face(ts,n==3)
            F[k]=meet(F[k],w) if k in F else w
            num[n]+=1
    return F,dict(num)
F,n=generate(list(E.items()))
print("genuine faces of depth 1",list(map(size,F.values())),"root",root(F,term),"operations",n,
      "sec",round(monotonic()-clock,2),flush=True)
for it in range(1,9):
    # Keep terminal and genuine face types separate; take the intersection
    # only AFTER composing each legal child-type tuple.
    B,n=generate(list(E.items())+list(F.items()),F)
    print("depth",it+1,"sizes",[(p,size(B[p])) for p in range(5)],"root",root(B,term),
          "operations",n,"sec",round(monotonic()-clock,2),flush=True)
    if all(B[p].rows==F[p].rows for p in F): break
    F=B
    if monotonic()-clock>195: break
```
