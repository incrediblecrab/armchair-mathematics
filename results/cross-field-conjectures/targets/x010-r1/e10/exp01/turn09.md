```python
import sympy as S
from collections import Counter
from time import monotonic

Q = S.Rational
z = S.symbols("z", real=True)
def norm(x):
    x = S.sympify(x)
    if x.is_Rational: return x
    return S.factor(S.radsimp(S.expand(x)))

def sign(x):
    x = norm(x)
    if x == 0: return 0
    if x.is_positive: return 1
    if x.is_negative: return -1
    d = S.sign(x)
    assert d in (-1,0,1), x
    return int(d)

def eq(x,y): return sign(x-y)==0
def le(x,y): return sign(x-y)<=0
def between(x,a,b): return le(a,x) and le(x,b)

def fg(k,x,r):
    if k==1:
        return ((3-r)*x+2*r-3)/2, ((1-r)*x+2*r-1)/2
    return ((3*r-1)*x+1-2*r)/2, (3*(r-1)*x+3-2*r)/2

def D(k,x,y,r):
    f,g=fg(k,x,r)
    return 2*(y*f-x*g)

def roots(k,y,r):
    a,b,c=S.Poly(D(k,z,y,r),z).all_coeffs()
    disc=norm(b*b-4*a*c)
    if sign(disc)<0: return []
    return [norm((-b+sg*S.sqrt(disc))/(2*a)) for sg in (-1,1)]

# Direct finite envelope construction; no numerical fixed-point iteration.
# At a least lower (greatest upper) pair, each coordinate is its original
# clipped end or its own D vanishes. Reducing (increasing) that coordinate
# weakly improves the other inequality. Both D's vanish only at axis pairs.
def envelope(E,r):
    a,b,c,d=E
    b=min(b,(2*r-1)/(r-1)); c=max(c,(2*r-3)/(3*(r-1)))
    if not le(a,b) or not le(c,d): return None
    ends=[]
    for sg,x,y in [(1,a,c),(-1,b,d)]:
        pts=[(x,y),(Q(1),Q(1)),(Q(2),Q(2,3))]
        pts += [(w,y) for w in roots(1,y,r)]
        pts += [(x,w) for w in roots(3,x,r)]
        P=[(s,t) for s,t in pts if between(s,a,b) and between(t,c,d)
           and sign(sg*D(1,s,t,r))<=0 and sign(sg*D(3,t,s,r))<=0]
        if not P: return None
        fn=min if sg==1 else max
        u,v=fn(i for i,j in P),fn(j for i,j in P)
        assert any(eq(i,u) and eq(j,v) for i,j in P)
        ends.append((u,v))
    (a,c),(b,d)=ends
    return (a,b,c,d) if le(a,b) and le(c,d) else None

def interval(E):
    a,b,c,d=E
    lo=max(Q(0),(a-1)/3,1-d)
    hi=min(Q(1,3),(b-1)/3,1-c)
    intercept=norm((a+b-1)/(a*b)+(c+d-1)/(c*d)-2)
    slope=norm(1/(c*d)-3/(a*b))
    if sign(slope)>0: lo=max(lo,norm(-intercept/slope))
    elif sign(slope)<0: hi=min(hi,norm(-intercept/slope))
    elif sign(intercept)<0: return None
    return (norm(lo),norm(hi)) if le(lo,hi) else None

def weights(a,b,m):
    assert between(m,a,b)
    if eq(a,b): return [(a,1/(2*a))]
    return [(a,norm((b-m)/(2*a*(b-a)))),(b,norm((m-a)/(2*b*(b-a))))]

def law(E,A):
    a,b,c,d=E; m,n=1+3*A,1-A
    laws=[]
    for l,h,L,H in [(max(a,Q(1)),min(b,Q(2)),max(c,Q(2,3)),min(d,Q(1))),E]:
        laws.append({(k,x):v for k,l1,h1,m1 in [(1,l,h,m),(3,L,H,n)]
                     for x,v in weights(l1,h1,m1)})
    p,q=laws
    mp,mq=norm(sum(p.values())),norm(sum(q.values()))
    assert le(mp,1) and le(1,mq)
    w=norm((1-mp)/(mq-mp)) if not eq(mp,mq) else Q(0)
    out={i:norm((1-w)*p.get(i,0)+w*q.get(i,0)) for i in p.keys()|q.keys()}
    return {i:v for i,v in out.items() if sign(v)!=0}

def certify(E,box,A,r):
    a,b,c,d=box
    m,n=norm(1+3*A),norm(1-A)
    if eq(A,0) or eq(A,Q(1,3)): tag="axis"
    elif eq(m,a) or eq(m,b):
        tag="rail-1 singleton"
        hi=max(roots(3,m,r))
        if not le(d,hi): d=hi; tag+=" / upper trim"
    elif eq(n,c) or eq(n,d):
        tag="rail-3 singleton"
        lo=min(roots(1,n,r))
        if not le(lo,a): a=lo; tag+=" / lower trim"
    else:
        tag="four corners"
        assert eq((a+b-m)/(a*b)+(c+d-n)/(c*d),2)
    p=law((a,b,c,d),A)
    rows=[sorted(i for i in p if i[0]==k) for k in (1,3)]
    rem={i:norm(v*i[1]*fg(*i,r)[1]) for i,v in p.items()}
    tang={i:norm(v*fg(*i,r)[0]) for i,v in p.items()}
    J={}
    assert all(sign(v)>=0 for v in rem.values())
    for i in rows[0]:
        for j in rows[1]:
            g=min(rem[i],rem[j])
            if not g: continue
            rem[i]=norm(rem[i]-g); rem[j]=norm(rem[j]-g)
            v=norm(g/(i[1]*j[1])); J[i,j]=v
            tang[i]=norm(tang[i]-i[1]*v); tang[j]=norm(tang[j]-j[1]*v)
    assert all(eq(v,0) for v in rem.values())
    for row in rows:
        assert eq(sum(tang[i] for i in row),0)
        tail=Q(0)
        for j,i in zip(row[:0:-1],row[-2::-1]):
            tail=norm(tail+tang[j])
            assert sign(tail)>=0
            if tail: J[i,j]=norm(tail/(j[1]-i[1]))
    X={i:(i[1]-1,i[0]*i[1]-2) for i in p}
    hubs=[(w-1,k*w-2) for k,ee in zip((1,3),(E[:2],E[2:])) for w in ee]
    assert eq(sum(p.values()),1) and all(sign(v)>0 for v in [*p.values(),*J.values()])
    for i,(u,v) in X.items():
        assert any(eq(u,U) and eq(v,V) for U,V in hubs) or eq(u*v,0) or eq(fg(*i,r)[1],0) or any(
            eq(r*(u-U)*v-u*(v-V),0) for U,V in hubs)
        for j,load in [(0,u),(1,r*v)]:
            assert eq(sum(w*(X[i][j]-X[h if i==g else g][j])
                          for (g,h),w in J.items() if g==i or h==i),p[i]*load)
    for j,moment in enumerate((A,1-3*A)):
        assert eq(sum(p[i]*X[i][j]**2 for i in p),moment)
    return tag,len(p)

cases=[
    ("5/8 23/12 2/3 25/24","80"),
    ("23/24 37/12 17/24 37/24","32"),
    ("1/8 41/24 3/8 13/12","16"),
    ("11/12 23/12 7/24 11/12","3/2"),
    ("3/2 2 2/3 2","8"),
    ("2/3 2 2/3 117/148","8"),
    ("37/26 2 2/3 2","8"),
    ("11/12 19/12 3/4 19/12","100"),
    ("1 29/12 17/24 31/24","16"),
    ("1/2 7/5 2/3 102/95","4"),
    ("1/12 43/24 7/24 1","80"),
    ("19/12 41/24 7/12 17/12","6"),
    ("5/4 7/4 1/2 3/4","9/8"),
]
start=monotonic(); stats=Counter()
for text,rate in cases:
    E=tuple(map(Q,text.split())); r=Q(rate)
    box=envelope(E,r); ab=interval(box) if box else None
    if ab:
        result=[certify(E,box,A,r) for A in sorted(set(ab))]
        stats.update(tag for tag,n in result)
        print(text,"r",r,"A",ab,result,flush=True)
    else: print(text,"r",r,"face empty",flush=True)
    if monotonic()-start>210: break
print("exact constructive endpoints:",dict(stats))
```
