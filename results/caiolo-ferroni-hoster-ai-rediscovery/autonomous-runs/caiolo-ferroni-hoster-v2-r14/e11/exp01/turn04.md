```python
from functools import cache
from fractions import Fraction as F
from itertools import combinations as C, combinations_with_replacement as CR
from math import comb, factorial, lcm
from time import monotonic

# All state is rebuilt in this run.
start=monotonic()
W=factorial(72).bit_length()+150
base=1<<W
@cache
def bn(n): return tuple(comb(n,i) for i in range(n))
def rank(a,b,c): return min(a+b+c,2+b+c,3+c,4)
def unpack(h,n):
    out=[]
    for _ in range(n):
        v=h%base
        if 2*v>=base: v-=base
        out.append(v); h=(h-v)>>W
    assert h==0
    return out
@cache
def T(a,b,c):
    r=rank(a,b,c); q=a+b+c-r
    I=sum(v*T(i,b,c)[0] for i,v in enumerate(bn(a)))
    J=sum(v*T(a,j,c)[1] for j,v in enumerate(bn(b)))
    h=0
    if q and (not a or rank(a-1,b,c)==r) and (not b or rank(a,b-1,c)==r) and (not c or rank(a,b,c-1)==r):
        K=sum(v*T(a,b,k)[2] for k,v in enumerate(bn(c)))
        s=unpack(I+J+K,q+1)
        u=-1; cs=[]
        for j in range(q):
            u+=s[q-j]-s[j]; cs.append(u)
        assert cs==cs[::-1] and (-1)**q*cs[0]>0
        for v in reversed(cs): h=(h<<W)+v
    return h,h+I,h+I+J
@cache
def G(n,l=0,p=0):
    a,b,c=(l,p-l,n-p) if p else (l,0,n-l)
    assert n<=72 and rank(a,b,c)==4
    L=n-5; h=unpack((-1)**(n-4)*T(a,b,c)[0],L+1)
    g=[]
    for j in range(L//2+1):
        g.append(h[j]-sum(v*comb(L-2*i,j-i) for i,v in enumerate(g)))
    return tuple(g)
def add(*gs): return tuple(map(sum,zip(*gs)))
def sub(g,h): return tuple(a-b for a,b in zip(g,h))
@cache
def empty(s):
    n=sum(s)
    return add(G(n),*(sub(G(n,l),G(n)) for l in s))
@cache
def delta(n,s):
    p=sum(s); dp=sub(G(n,0,p),G(n))
    return add(dp,*(sub(sub(G(n,l,p),G(n,l)),dp) for l in s))
def gamma(s,Bs):
    return add(empty(s),*(delta(sum(s),tuple(sorted(s[i] for i in B))) for B in Bs))
def ev(g,t):
    if t is None: return (-1)**(len(g)-1)*g[-1]
    a,b=t.as_integer_ratio(); h=g[-1]; v=1
    for w in g[-2::-1]:
        v*=b; h=w*v-a*h
    return h
@cache
def sep(n):
    g=G(n); d=len(g)-1
    if n==15: z=(F(0),F(15,4096),F(7,128),F(9,32),F(2),None)
    else:
        for step in (8,32,128):
            best=[]
            for e in range(-n-6,13):
                scale=F(2)**e
                for k in range(step,2*step):
                    t=scale*k/step; v=ev(g,t)
                    if not v: continue
                    sign=1 if v>0 else -1
                    if not best or best[-1][0]!=sign: best.append((sign,t,0,1))
                    den=ev(g,-t)
                    if abs(v)*best[-1][3]>best[-1][2]*den: best[-1]=(sign,t,abs(v),den)
            if len(best)==d+1: break
        assert len(best)==d+1
        z=(F(0),*(row[1] for row in best[1:-1]),None)
    assert len(z)==d+1 and all((-1)**j*ev(g,t)>0 for j,t in enumerate(z))
    return z
@cache
def D(n,s):
    return tuple((-1)**j*ev(delta(n,s),t) for j,t in enumerate(sep(n)))
@cache
def geo(k):
    pairs=list(C(range(k),2)); ix={p:i for i,p in enumerate(pairs)}
    rows=[]
    for b in range(2,k):
        for B in C(range(k),b):
            idx=tuple(ix[p] for p in C(B,2))
            rows.append((B,idx,sum(1<<j for j in idx)))
    return pairs,rows,lcm(*(comb(b,2) for b in range(3,k)))

def optimum(s,raw,j,cols):
    pairs,rows,scale=geo(len(s)); m=len(pairs)
    pc=[min(0,q[j]) for q in cols[:m]]
    initial=raw+sum(pc)
    items=[]
    for (B,idx,mask),q in zip(rows[m:],cols[m:]):
        gain=sum(pc[i] for i in idx)-q[j]
        if gain>0: items.append((gain*(scale//len(idx)),gain,mask,B))
    items.sort(reverse=True)
    best=0; choice=(); nodes=0
    def search(rows,free,profit,Bs):
        nonlocal best,choice,nodes
        nodes+=1
        if profit>best: best,choice=profit,Bs
        if not rows or rows[0][0]*free.bit_count()<=(best-profit)*scale: return
        charged=0; upper=0
        for rate,gain,mask,B in rows:
            upper+=rate*(mask&~charged).bit_count(); charged|=mask
        if upper<=(best-profit)*scale: return
        for i,(rate,gain,mask,B) in enumerate(rows):
            if rate*free.bit_count()<=(best-profit)*scale: break
            search([r for r in rows[i+1:] if not r[2]&mask],free^mask,profit+gain,Bs+(B,))
    search(items,(1<<m)-1,0,())
    used={p for B in choice for p in C(B,2)}
    Bs=choice+tuple(p for p,q in zip(pairs,pc) if q<0 and p not in used)
    assert all(len(set(A)&set(B))<=1 for A,B in C(Bs,2))
    value=initial-best
    return value,Bs,nodes

def test(s):
    n=sum(s); pairs,rows,_=geo(len(s))
    cols=[D(n,tuple(s[i] for i in B)) for B,_,_ in rows]
    vals=[]; nodes=0; shapes=set()
    for j,t in enumerate(sep(n)):
        raw=(-1)**j*ev(empty(s),t)
        assert raw>0
        w,Bs,h=optimum(s,raw,j,cols)
        assert w==(-1)**j*ev(gamma(s,Bs),t)
        if w<=0: print("SEPARATOR LEAD",s,j,t,w,Bs,gamma(s,Bs),flush=True)
        vals.append((F(w,raw),j,Bs))
        shapes.add(tuple(sorted(map(len,Bs),reverse=True))); nodes+=h
    return vals,nodes,shapes

assert gamma((3,3,4,5),[(0,1),(0,3),(1,2),(2,3)])==(726,1054688,55563078,444454155,640652739,86229531)
fano=[B for B in C(range(7),3) if ((B[0]+1)^(B[1]+1)^(B[2]+1))==0]
assert gamma((3,)*7,fano)[-1]==247455941126399
for s in [(3,)*7,(3,3,4,4,4,6,6),(3,)*8,(3,3,3,4,4,5,5,6),(3,)*9,(3,3,3,3,4,4,4,4,4)]:
    vals,nodes,shapes=test(s)
    ratio,j,Bs=min(vals)
    print("sample",s,"signs",len(vals),"min ratio",str(ratio),"at",j,str(sep(sum(s))[j]),
          "shapes",sorted(shapes),"nodes",nodes,flush=True)
    if s==(3,)*7:
        print("minimizer",Bs,"Gamma",gamma(s,Bs),"separators",list(map(str,sep(21))),flush=True)

for k in range(4,8):
    count=signs=bad=nodes=0; worst=None; shapes=set(); finished=True
    for s in CR(range(3,8),k):
        if sum(s)>36: continue
        if monotonic()-start>242: finished=False; break
        vals,h,sh=test(s)
        nodes+=h; shapes|=sh; count+=1; signs+=len(vals)
        bad+=sum(v<=0 for v,j,B in vals)
        v,j,B=min(vals)
        if worst is None or v<worst[0]: worst=(v,s,j,B)
    print("sweep",k,"complete",finished,"profiles",count,"signs",signs,"bad",bad,"nodes",nodes,
          "shapes",sorted(shapes),"worst",worst,"seconds",round(monotonic()-start,1),flush=True)
    if not finished: break
```
