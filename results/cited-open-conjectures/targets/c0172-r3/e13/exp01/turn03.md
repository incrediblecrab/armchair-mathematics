```python
from itertools import permutations, product
from functools import lru_cache, reduce
from collections import Counter
import time, operator
start=time.monotonic()
def sat(a): return 15 if a.bit_count()>=3 else a
S=[(u,r,a,b) for u,r,a,b in product(range(4),range(4),range(1,16),range(1,16))
   if a==sat(a) and b==sat(b) and a>>r&1 and b>>u&1]
idx={s:i for i,s in enumerate(S)}
bits=[1<<i for i in range(len(S))]
assert len(S)==400
cm=[sum(bits[i] for i,s in enumerate(S) if s[0]==c) for c in range(4)]
class T:
    def __init__(self,rows): self.rows=tuple(rows)
@lru_cache(maxsize=60000)
def img(t,m):
    z=0
    while m:
        b=m&-m
        z|=t.rows[b.bit_length()-1]
        m-=b
    return z
P=[]
for p in permutations(range(4)):
    pm=[sum(1<<p[c] for c in range(4) if a>>c&1) for a in range(16)]
    P.append(T(bits[idx[p[u],p[r],pm[a],pm[b]]] for u,r,a,b in S))
orb={}
used=set()
for i in range(len(S)):
    if i not in used:
        orb[i]={p.rows[i].bit_length()-1:p for p in P}
        used.update(orb[i])
def lift(f):
    rows=[0]*400
    for i,oo in orb.items():
        m=f(i)
        for j,p in oo.items(): rows[j]=img(p,m)
    return T(rows)
def mul(t,w): return lift(lambda i:img(w,t.rows[i]))
def move(i,c):
    u,r,a,b=S[i]
    if c: return sum(bits[idx[v,r,(1<<u)|(1<<r),sat(b|(1<<v))]]
                     for v in range(4) if sat(a|(1<<v))==15)
    return sum(bits[idx[u,v,sat(a|(1<<v)),(1<<u)|(1<<r)]]
               for v in range(4) if sat(b|(1<<v))==15)
R=lift(lambda i:move(i,0)); C=lift(lambda i:move(i,1))
I=T(bits)
add=[T(bits[idx[u,r,sat(a|k),b]] for u,r,a,b in S) for k in range(16)]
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
                        y=img(t,m)
                        if seen==15:
                            nd[15]=nd.get(15,0)|img(add[hb],y)
                        else:
                            for c,mask in enumerate(cm):
                                part=y&mask
                                if part:
                                    k=sat(seen|(1<<c))
                                    nd[k]=nd.get(k,0)|img(add[hb],part)
                    dp=nd
                for seen,m in dp.items():
                    if sat(seen|(1<<v))==15:
                        ans|=img(add[(1<<u)|hb],img(ts[-1],m)&cm[v])
        return ans
    return lift(row)
def meet(t,w): return T(a&b for a,b in zip(t.rows,w.rows))
def size(t): return sum(t.rows[i].bit_count()*len(o) for i,o in orb.items())
def trace(t): return sum(len(o) for i,o in orb.items() if t.rows[i]&bits[i])
def loss(t,w): return sum((t.rows[i]&~w.rows[i]).bit_count() for i in orb)
seen={}; ks=[]; k=0; t=I
while (min(k,4),t.rows) not in seen:
    seen[min(k,4),t.rows]=k
    ks.append((min(k,4),down(mul(t,C))))
    t=mul(t,R); k+=1
print("R^k repeats at",k,"from",seen[min(k,4),t.rows],flush=True)
E={p:reduce(meet,(w for q,w in ks if q==p)) for p in range(5)}
H=E.copy()
for roundno in range(80):
    B=H.copy()
    for p,q in product(H,E):
        k=min(4,p+q)
        B[k]=meet(B[k],mul(H[p],E[q]))
    if all(H[k].rows==B[k].rows for k in H): break
    H=B
print("common paths sizes/trace",[(size(t),trace(t)) for t in H.values()],"round",roundno)
for kind,arity in [('concat',2),('triangle',2),('hub',3)]:
    fails=Counter(); worst=[]
    for ps in product(range(5),repeat=arity):
        k=min(4,sum(ps))
        ts=[H[p] for p in ps]
        w=mul(*ts) if kind=='concat' else down(face(ts,kind=='hub'))
        z=loss(H[k],w)
        fails[k,bool(z)]+=1
        if z: worst.append((z,ps,size(w)))
    print(kind,dict(fails),"worst",sorted(worst,reverse=True)[:5],flush=True)
print("elapsed",round(time.monotonic()-start,2))
```
