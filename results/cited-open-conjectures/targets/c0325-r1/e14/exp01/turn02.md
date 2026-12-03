```python
from pathlib import Path
import subprocess, sys
w = Path("/tmp/twelve_secants_hctoo5dl")
(w/"charts.py").write_text(r'''
from red import *
import sympy as sp
from sympy.polys.rings import ring
from sympy import ZZ
from itertools import product
from functools import reduce

def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def prim(v):
    g=reduce(lambda a,b:a.gcd(b),[x for x in v if x],None) if False else None
    non=[x for x in v if x]
    if not non: raise ValueError("identically undefined construction")
    g=reduce(lambda a,b:a.gcd(b),non)
    if non[0].LC<0: g=-g
    return tuple(x.exquo(g) for x in v)
def complexity(v):
    return (sum(len(x) for x in v),sum(max((sum(m) for m in x),default=0) for x in v))
def chart(L,order,d):
    A,*var=ring(' '.join(('t','u','v','w')[:d]),ZZ)
    z,o=A.zero,A.one
    pts=dict(zip(order,[(o,z,z),(z,o,z),(z,z,o),(o,o,o)]))
    j=0
    for i in order[4:]:
        through=[]
        for l in L:
            if l>>i&1:
                known=[a for a in pts if l>>a&1]
                if len(known)>=2:
                    pairs=[(a,b) for a,b in combinations(known,2)]
                    a,b=min(pairs,key=lambda ab:complexity(pts[ab[0]])[0]+complexity(pts[ab[1]])[0])
                    through.append((prim(cross(pts[a],pts[b])),a,b))
        if not through:
            P=(var[j],var[j+1],o); j+=2
        elif len(through)==1:
            _,a,b=through[0]
            P=tuple(x+var[j]*y for x,y in zip(pts[a],pts[b])); j+=1
        else:
            c,e=min(combinations(through,2),key=lambda ce:complexity(ce[0][0])[0]+complexity(ce[1][0])[0])
            P=prim(cross(c[0],e[0]))
        pts[i]=P
    assert j==d
    P=[pts[i] for i in range(9)]
    eq=set(); ne=set()
    for a,b,c in combinations(range(9),3):
        v=dot(cross(P[a],P[b]),P[c])
        zero=any(l&mask((a,b,c))==mask((a,b,c)) for l in L)
        if not v:
            if not zero: raise ValueError("forced unintended triple")
        elif v.is_ground:
            if zero: raise ValueError("required triple impossible")
        else:
            if v.LC<0: v=-v
            if zero: eq.add(v.primitive()[1])
            else: ne.update(f for f,k in v.factor_list()[1])
    for f in list(eq):
        g=f
        for h in ne:
            while not g.rem(h): g=g.exquo(h)
        eq.remove(f)
        if g.is_ground: raise ValueError("required triple contradicts nonvanishing")
        eq.add(g)
    return A,P,eq,ne

if __name__=="__main__":
    D=pickle.load(open(W/"red.pkl","rb"))
    hist=Counter()
    for i,(L,(d,order)) in enumerate(D):
        try:
            A,P,E,N=chart(L,order,d)
        except ValueError as ex:
            hist[(d,str(ex))]+=1
            continue
        if d==1 and E:
            f=reduce(lambda a,b:a.gcd(b),E)
            roots=sp.polys.polytools.intervals(f.as_expr())
            key="isolated real roots: "+str(len(roots))
        else:
            key="free" if not E else "constrained"
        hist[(d,key)]+=1
        if d>1 or E:
            print(i, "d",d, "pencil",tuple(l.bit_count()-1 for l in L if l&256),
                  "eq",list(map(str,E)), "ne factors",len(N),
                  "anchors",sum(not(a&b) for a,b in combinations([l for l in L if l<256],2)))
    print("chart summary",sorted(hist.items()))
''')
subprocess.run([sys.executable,str(w/"charts.py")],check=True)
```
