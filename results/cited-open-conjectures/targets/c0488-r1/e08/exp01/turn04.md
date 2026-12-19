```python
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
from time import monotonic

start = monotonic()
def log(*x):
    print(*x, "seconds", round(monotonic()-start, 2), flush=True)

# Eleven base-128 digits. Every coefficient, including that of the CI,
# is <64, so the guard bit tests all componentwise inequalities exactly.
N = 11
G = sum(64 << (7*i) for i in range(N))
def pk(a): return sum(x << (7*i) for i,x in enumerate(a))
def at(h,i): return (h >> (7*i)) & 127
def vec(h): return tuple(at(h,i) for i in range(N))
def le(a,b): return ((G+b-a) & G) == G
@lru_cache(None)
def U(v,q=0):
    a = [1]
    for j in range(v):
        b = [0]*(len(a)+(1 if j<q else 2))
        for i,k in enumerate(a):
            for t in range(2 if j<q else 3): b[i+t] += k
        a = b
    return tuple(a)
@lru_cache(None)
def cap(v,q): return pk(U(v,q))
@lru_cache(None)
def grow(i,x):
    s, val = x, 0
    for j in range(i,0,-1):
        if not s: break
        k = j
        while comb(k+1,j) <= s: k += 1
        val += comb(k+1,j+1)
        s -= comb(k,j)
    return val - (i>=2 and x>0)
@lru_cache(140000)
def link(v,q,h):
    u = U(v,q)
    return pk(x-at(h,len(u)-1-i) for i,x in enumerate(u))
def dual(h): return link(5,0,h)

def raw(v,q):
    u=U(v,q); s=len(u)-1
    def rec(xs):
        i=len(xs)
        if i==s+1:
            yield pk(xs); return
        ub=u[i] if i<2 else min(u[i],grow(i-1,xs[-1]))
        for y in range(ub+1):
            if s-i>=1 and u[i-1]-xs[-1]>grow(s-i,u[i]-y): continue
            if i==s and y: continue
            yield from rec(xs+(y,))
    return set(rec((1,))) | {0,pk(u)}

class Splits:
    def __init__(self,D):
        self.D,self.index=D,{}
    def bs(self,B,d,h):
        key=(B,d); m=(1<<(7*(d+1)))-1
        if key not in self.index:
            a=defaultdict(list)
            for x in self.D[B]: a[x&m].append(x)
            self.index[key]=a
        return self.index[key].get((h&m)-(1<<(7*d)),())
    def opts(self,h,d,B,C):
        sh=7*d
        if h in self.D[B]: yield h,0
        if not at(h,d): return
        bs=self.bs(B,d,h)
        if len(bs)<=len(self.D[C]):
            for b in bs:
                if le(b,h):
                    c=(h-b)>>sh
                    if c in self.D[C] and le(c,h): yield b,c
        else:
            for c in self.D[C]:
                z=c<<sh
                if c and z.bit_length()<=7*N and le(c,h) and le(z,h):
                    b=h-z
                    if b in self.D[B]: yield b,c
def compatible(X,Y):
    return any(le(c,e) and le(p,b) for b,c in X for e,p in Y)
def fourtest(v,q,h,D,db):
    if not h or not v: return True
    e=at(h,1)
    if e<v: return h in D[e,max(0,q-v+e)]
    if q and h not in D[v,q-1]: return False
    miss=comb(v+1,2)-at(h,2)
    if miss and not q and h not in D[v,1]: return False
    small=(v-1,max(0,q-1))
    if v>=2 and miss>=2 and h not in D[v,2]:
        if miss>v: return False
        X=list(db.opts(h,1,small,(v-miss,max(0,q-miss))))
        if not X or not compatible(X,list(db.opts(h,1,small,small))): return False
    if at(h,2)<=2*v-2:
        X=list(db.opts(h,1,small,small))
        if not compatible(X,X): return False
    if at(h,3)<=v+comb(v+1,2)-2:
        Q=(v,max(1,q))
        X=list(db.opts(h,1,small,Q))
        if not X or not compatible(X,list(db.opts(h,2,Q,small))): return False
    return True

D={(v,q):raw(v,q) for v in range(5) for q in range(min(v,2)+1)}
while True:
    db=Splits(D); E={}
    for (v,q),S in D.items():
        good={h for h in S if fourtest(v,q,h,D,db)}
        E[v,q]={h for h in good if link(v,q,h) in good}
    if D==E: break
    D=E
assert len(D[4,0])==1712
log("audited tables",[(k,len(x)) for k,x in D.items()])

@lru_cache(250000)
def pre(v,q,h,strong):
    if v<5 and strong: return h in D[v,q]
    if not le(h,cap(v,q)): return False
    for g in (h,link(v,q,h)):
        if not g: continue
        if at(g,0)!=1: return False
        if any(at(g,i+1)>grow(i,at(g,i)) for i in range(1,len(U(v,q))-1)):
            return False
        e=at(g,1)
        if e<v:
            if not pre(e,max(0,q-v+e),g,strong): return False
        elif v and not q and at(g,2)<comb(v+1,2):
            if not pre(v,1,g,strong): return False
    return True

u=U(5)
def edge(i,x,y):
    return y<=grow(i,x) and u[i]-x<=grow(9-i,u[i+1]-y)
arms=[(1,5,x,y,z) for x in (14,15) for y in range(31) for z in range(46)
      if edge(1,5,x) and edge(2,x,y) and edge(3,y,z)]
right=[(sum(b),b[4],tuple(u[i]-b[i] for i in range(4,-1,-1)))
       for b in arms if 45-b[2]-b[3]>=7]
mid={(x,y) for x in range(46) for y in range(52) if edge(4,x,y)}
H=[]; rawcount=weakcount=0
for a in arms:
    k=125-sum(a)-sum(u[:5])
    for sb,b4,tail in right:
        m=k+sb
        if (a[4],m) in mid and (b4,51-m) in mid:
            h=pk(a+(m,)+tail)
            rawcount+=1
            if pre(5,0,h,False):
                weakcount+=1
                if pre(5,0,h,True): H.append(h)
log("paired growth / basic bounds / audited smaller types",rawcount,weakcount,len(H))
assert (rawcount,weakcount)==(45369,11830)

@lru_cache(120000)
def product_local(q,h):
    if not h or at(h,1)<5: return True
    small=(4,max(0,q-1)); miss=15-at(h,2)
    if miss>=2 and not pre(5,2,h,True):
        if miss>5: return False
        X=list(db.opts(h,1,small,(5-miss,max(0,q-miss))))
        if not X or not compatible(X,list(db.opts(h,1,small,small))): return False
    if at(h,2)<=8:
        X=list(db.opts(h,1,small,small))
        if not compatible(X,X): return False
    if at(h,3)<=18:
        Q=max(1,q)
        def okQ(x): return pre(5,Q,x,True) and pre(5,0,x,True)
        X=[(h,0)] if h in D[small] else []
        if at(h,1):
            for b in db.bs(small,1,h):
                if le(b,h):
                    c=(h-b)>>7
                    if le(c,h) and okQ(c): X.append((b,c))
        if not X: return False
        if okQ(h) and compatible(X,[(h,0)]): return True
        for p in D[small]:
            z=p<<14
            if p and le(p,h) and le(z,h):
                e=h-z
                if okQ(e) and compatible(X,[(e,p)]): return True
        return False
    return True
def product_ok(h):
    if not pre(5,0,h,True): return False
    for a in (h,dual(h)):
        if not product_local(0,a): return False
        if at(a,1)==5 and at(a,2)<15:
            if not product_local(1,a) or not product_local(1,link(5,1,a)):
                return False
    return True

ctrl=sum(x<<(7*j) for j,x in enumerate((pk(U(4)),pk(U(3)),pk(U(3,1)))))
assert sum(vec(ctrl))==126 and sum(vec(ctrl)[7:])==7 and product_ok(ctrl)
H1=[h for h in H if product_ok(h)]
log("after product tests",len(H1),"by tail",sorted(Counter(sum(vec(h)[7:]) for h in H1).items()))

buckets=defaultdict(list)
for q in (0,1):
    for b in sorted(D[4,q],key=lambda b:(sum(vec(b)),b),reverse=True):
        if b: buckets[q,at(b,1),at(b,2)].append(b)

@lru_cache(180000)
def layers(h,prev,q,first=False):
    if not h: return ()
    if not first and h in D[4,q] and le(h,prev): return (h,)
    e=at(h,1)
    if not e: return None
    h2=at(h,2)
    # c=(h-b)/z is a quotient of h, so c1=h2-b2 <= e.
    # For the initial generic l there is no quadric divisible by l:
    # there is at most one quadric, and generic l avoids its factors.
    b2s=(h2-5,) if first else range(min(at(prev,2),h2),max(-1,h2-e-1),-1)
    for t in b2s:
        for b in buckets.get((q,e-1,t),()):
            if not le(b,prev) or not le(b,h): continue
            c=(h-b)>>7
            if not le(c,h) or not pre(5,q,c,True) or (q and not pre(5,0,c,True)): continue
            r=layers(c,b,q)
            if r is not None: return (b,)+r
    return None

def test(h):
    q=int(at(h,2)==14)
    return layers(h,cap(4,q),q,True)
def witness(h):
    a=test(h); q=int(at(h,2)==14)
    assert a and all(x in D[4,q] for x in a)
    assert all(le(y,x) for x,y in zip(a,a[1:]))
    assert sum(x<<(7*j) for j,x in enumerate(a))==h
    return [vec(x)[:(x.bit_length()+6)//7] for x in a]
log("control",vec(ctrl),witness(ctrl),"linked control",vec(dual(ctrl)),witness(dual(ctrl)))

H1.sort(key=lambda h:(sum(abs(at(h,i)-at(ctrl,i)) for i in range(N)),vec(h)))
surv=[]; one=0
for i,h in enumerate(H1,1):
    if test(h) is not None:
        one+=1
        if test(dual(h)) is not None:
            if not surv:
                log("nearest numerical target",vec(h),"link",vec(dual(h)),
                    "layer witnesses",witness(h),witness(dual(h)))
            surv.append(h)
    if i%1000==0: log("layer progress / one side / both",i,one,len(surv))
log("finished: product input / one-sided layers / two-sided layers",len(H1),one,len(surv))
print("survivors by tail",sorted(Counter(sum(vec(h)[7:]) for h in surv).items()))
print("survivors by (a2, linked a2)",
      sorted(Counter((at(h,2),at(dual(h),2)) for h in surv).items()))
```
