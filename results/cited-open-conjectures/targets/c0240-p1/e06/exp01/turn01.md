```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="eight_point_", dir="."))
source = r'''
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import gcd, lcm

TEMPLATES = [(0,p) for p in [(6,1,1),(5,2,1),(4,3,1),(4,2,2),(3,3,2)]]
TEMPLATES += [(3,(3,1,1)),(3,(2,2,1)),(4,(2,1,1)),(5,(1,1,1))]
I = ((1,0,0),(0,1,0),(0,0,1))
ZERO = (0,0,0)
ROOT = (1,ZERO,I)

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2],
            a[0]*b[1]-a[1]*b[0])

@lru_cache(None)
def bez(a,b):
    if b == 0:
        return abs(a), (1 if a>=0 else -1), 0
    g,x,y = bez(b,a%b)
    return g,y,x-(a//b)*y

@lru_cache(None)
def frame(a):
    # For primitive a, columns u,v,w are unimodular and a.(u,v,w)=(1,0,0).
    A,B,C = a
    g,x,y = bez(A,B)
    if not g:
        assert abs(C)==1
        return (0,0,C),(1,0,0),(0,1,0)
    h,r,t = bez(g,C)
    assert h==1
    return (r*x,r*y,t),(-B//g,A//g,0),(-C*x,-C*y,g)

def frac(p,q):
    p %= q
    g=gcd(p,q)
    return p//g,q//g

def origin(q,p):
    g=gcd(q,*p)
    return q//g,tuple((x%q)//g for x in p)

def primitive(a):
    h=gcd(*a)
    if next(x for x in a if x)<0: h=-h
    return tuple(x//h for x in a)

def forms(template):
    # (integer coefficient vector, numerator of constant with denominator m or 1)
    m,parts=template
    if not m:
        return [((j,int(b==1),int(b==2)),0)
                for b,L in enumerate(parts) for j in range(L)]
    return [(ZERO,j) for j in range(m)] + [
        (I[b],j) for b,L in enumerate(parts) for j in range(L)]

def planes(template,degree):
    F=forms(template)
    m=template[0] or 1
    sums=set()
    for ix in combinations_with_replacement(range(8),degree):
        sums.add((tuple(sum(F[i][0][b] for i in ix) for b in range(3)),
                  sum(F[i][1] for i in ix)%m))
    out=set()
    for (a,A),(b,B) in combinations(sorted(sums),2):
        v=tuple(x-y for x,y in zip(a,b))
        if not any(v): continue
        d=primitive(v)
        j=next(i for i in range(3) if d[i])
        g=v[j]//d[j]
        p=(B-A)*(1 if g>0 else -1)
        for k in range(abs(g)):
            out.add((d,*frac(p+k*m,abs(g)*m)))
    return sorted(out)

def plane_chart(P):
    a,p,q=P
    u,v,w=frame(a)
    Q,O=origin(q,tuple(p*x for x in u))
    return Q,O,(v,w)

def lines(P,R):
    a,p,q=P
    b,r,h=R
    c=cross(a,b)
    if not any(c): return
    d=primitive(c)
    e=frame(d)[0]
    u,v,w=frame(a)
    g,X,Y=bez(dot(b,v),dot(b,w))
    assert g>0
    # z=p*u/q + lambda*(X*v+Y*w); b.z=r/h.
    L=lcm(q,h)
    U=tuple(p*(L//q)*x for x in u)
    V=tuple(X*x+Y*y for x,y in zip(v,w))
    C=r*(L//h)-dot(b,U)
    Q=L*g
    for j in range(g):
        O=tuple(g*x+(C+j*L)*y for x,y in zip(U,V))
        off=dot(e,O)
        Q0,O0=origin(Q,tuple(x-off*y for x,y in zip(O,d)))
        yield Q0,O0,(d,)

def point_cuts(line,P):
    q,O,(d,)=line
    a,p,h=P
    slope=dot(a,d)
    if not slope: return
    L=lcm(q,h)
    C=(p*(L//h)-dot(a,O)*(L//q))*(1 if slope>0 else -1)
    g=abs(slope)
    Q=L*g
    U=tuple(x*(Q//q) for x in O)
    for j in range(g):
        yield origin(Q,tuple(x+(C+j*L)*y for x,y in zip(U,d)))

def model(template,chart):
    q,O,axes=chart
    m=template[0] or 1
    L=lcm(q,m)
    F=forms(template)
    coeff=[tuple(dot(a,v) for v in axes) for a,c in F]
    K=1+6*max([1]+[abs(x) for row in coeff for x in row]+
              [abs(v[0]) for v in axes])
    def value(a,c,row):
        z=dot(a,O)*(L//q)+c*(L//m)
        for x in row: z=z*K+x
        return z
    n=L*K**len(axes)
    D=tuple(value(a,c,row)%n for (a,c),row in zip(F,coeff))
    s=(n//m if template[0] else
       value(I[0],0,tuple(v[0] for v in axes))%n)
    g=gcd(n,s,*D)
    return n//g, tuple(x//g for x in D), s//g

SUB=[sum(1<<j for j in range(256) if j&i==j) for i in range(256)]
def screen(n,D,s):
    if len(set(D))!=8 or 2*s%n==0: return "invalid",()
    delta=[[(x-y)%n for y in D] for x in D]
    shifts={}
    for i,row in enumerate(delta):
        for v in row: shifts[v]=shifts.get(v,0)|(1<<i)
    r=shifts[s].bit_count()
    assert r>=5
    if r<6 and not any(v not in (0,s,n-s) and w.bit_count()>=5
                       for v,w in shifts.items()):
        return "overlap",()
    ids={v:1<<j for j,v in enumerate(shifts)}
    rowbits=[sum(ids[v] for v in row) for row in delta]
    P=[(1<<len(ids))-1]*256
    klist=[8]*256
    for H in range(1,256):
        b=H&-H
        P[H]=P[H^b]&rowbits[b.bit_length()-1]
        klist[H]=P[H].bit_count()
    freq=Counter(klist)
    elig={k:sum(1<<h for h,c in enumerate(klist) if c>=k)
          for k in freq if k>=2 and k*sum(v for j,v in freq.items() if j>=k)>=257}
    if not elig: return "incidence",()
    tested=set()
    keep=[]
    for H in range(1,256):
        k=klist[H]
        if k not in elig: continue
        i=(H&-H).bit_length()-1
        J=tuple(j for j,v in enumerate(delta[i]) if P[H]&ids[v])
        if J in tested: continue
        tested.add(J)
        E=elig[k]
        total=0
        for index,j in enumerate(J):
            old=0
            for b in J[:index]:
                old |= SUB[shifts[delta[j][b]]]
            total+=(E&~old).bit_count()
        if total>=257: keep.append((J,total))
    return ("pass" if keep else "union"),tuple(keep)
'''
(work/"eight.py").write_text(source)
ns = {}
exec(source,ns)
import pickle, time
from collections import Counter
from itertools import combinations
start=time.monotonic()
atlas=[]
for T in ns["TEMPLATES"]:
    planes=ns["planes"](T,2)
    line_set={c for P,R in combinations(planes,2) for c in ns["lines"](P,R)}
    levels=[[ns["ROOT"]],[ns["plane_chart"](p) for p in planes],sorted(line_set)]
    passes=[]
    counts=[]
    for level in levels:
        cnt=Counter()
        for chart in level:
            result,J=ns["screen"](*ns["model"](T,chart))
            cnt[result]+=1
            if J: passes.append((chart,J))
        counts.append(dict(cnt))
    atlas.append((T,planes,levels[2],passes))
    print(T,"root/planes/lines:",counts,flush=True)
with (work/"atlas.pkl").open("wb") as f: pickle.dump(atlas,f)
print("workspace",str(work),"seconds",round(time.monotonic()-start,1),flush=True)
```
