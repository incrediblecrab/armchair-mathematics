```python
from itertools import combinations, product, permutations
from math import comb, factorial, gcd, prod
from collections import Counter
from time import monotonic

def sturm(g):
    def primitive(p):
        while p and not p[-1]:
            p.pop()
        if not p: return []
        d=gcd(*p)
        return [v//d for v in p]
    seq=[primitive(list(g)),primitive([i*g[i] for i in range(1,len(g))])]
    while seq[-1]:
        a=seq[-2][:]; b=seq[-1]
        while len(a)>=len(b):
            k=len(a)-len(b); c=a[-1]; t=abs(b[-1])
            a=[v*t for v in a]
            if b[-1]<0: c=-c
            for j,v in enumerate(b): a[k+j]-=c*v
            a=primitive(a)
        seq.append([-v for v in a])
    seq.pop()
    def variations(xs):
        a=[v>0 for v in xs if v]
        return sum(x!=y for x,y in zip(a,a[1:]))
    return (len(seq[-1])-1,variations([(-1)**(len(p)-1)*p[-1] for p in seq]),
            variations([p[0] for p in seq]))

def direct(name,k,blocks,group,expected):
    start=monotonic()
    E=frozenset(range(k))
    Z={frozenset():0,E:4,**{frozenset([i]):2 for i in E},
                         **{frozenset(B):3 for B in blocks}}
    for X,Y in product(Z,repeat=2):
        if X<Y: assert 0<Z[Y]-Z[X]<3*len(Y-X)
        meets=[A for A in Z if A<=X&Y]
        joins=[A for A in Z if X|Y<=A]
        meet=max(meets,key=len); join=min(joins,key=len)
        assert all(A<=meet for A in meets) and all(join<=A for A in joins)
        assert Z[X]+Z[Y]>=Z[meet]+Z[join]+3*len((X&Y)-meet)
    assert all({frozenset(g[i] for i in B) for B in Z}==set(Z) for g in group)

    def dualrank(f):
        c=[3-i for i in f]; m=sum(c)
        r=min(m,4,2+m-max(c),*(3+m-sum(c[i] for i in B) for B in blocks))
        return 3*k-m-4+r
    orbit={}; reps=[]
    for f in product(range(4),repeat=k):
        if f in orbit: continue
        r=dualrank(f)
        isflat=all(dualrank(f[:i]+(v+1,)+f[i+1:])>r for i,v in enumerate(f) if v<3)
        idx=len(reps) if isflat else -1
        for g in group: orbit[tuple(f[i] for i in g)]=idx
        if isflat: reps.append((r,f))
    order=sorted(range(len(reps)),key=reps.__getitem__)
    new={old:j for j,old in enumerate(order)}
    orbit={f:new[i] for f,i in orbit.items() if i>=0}
    reps=[reps[i] for i in order]
    nr=len(reps); n=3*k; L=n-5
    numflats=sum(prod(comb(3,v) for v in f) for f in orbit)
    Zrows=[]
    for i,(r,f) in enumerate(reps):
        row=Counter()
        for b in product(*(range(v,4) for v in f)):
            j=orbit.get(b)
            if j is not None:
                row[j]+=prod(comb(3-v,w-v) for v,w in zip(f,b))
        assert row.pop(i)==1 and all(j>i and reps[j][0]>r for j in row)
        Zrows.append(list(row.items()))

    # Evaluate the integer polynomials at B. Every H coefficient is < B:
    # Theorem 4.9 bounds H(1) by 2^n times the number of maximal chains, <= 2^n n!.
    W=factorial(n).bit_length()+n+3; B=1<<W
    H=[0]*nr; H[-1]=1
    for i in range(nr-2,-1,-1):
        r=reps[i][0]; mu=[0]*nr; mu[i]=1; rev=[0]*nr
        for u in range(i,nr):
            m=mu[u]
            if not m: continue
            term=m<<((reps[u][0]-r)*W)
            rev[u]+=term
            for j,v in Zrows[u]:
                mu[j]-=m*v
                rev[j]+=term*v
        for j,c in enumerate(rev[i+1:],i+1):
            if not c: continue
            a,rem=divmod(c if (reps[j][0]-r)%2==0 else -c,B-1)
            assert rem==0
            H[i]+=a*H[j]
    h=[]; a=H[0]
    for j in range(L+1): h.append(a%(1<<W)); a>>=W
    assert a==0 and h==h[::-1] and min(h)>0
    g=[]
    for j in range(L//2+1):
        g.append(h[j]-sum(v*comb(L-2*i,j-i) for i,v in enumerate(g)))
    assert tuple(g)==expected,(name,g,expected)
    result=sturm(g)
    assert result==(0,len(g)-1,0)
    print(name,"cyclic-flat axioms pass; labeled dual flats",numflats,"orbits",nr,
          "kernel Gamma",tuple(g),"Sturm (gcd degree,V(-inf),V(0))",result,
          "seconds",round(monotonic()-start,2),flush=True)

fano=[t for t in combinations(range(7),3) if (t[0]+1)^(t[1]+1)^(t[2]+1)==0]
fg=[]
for a,b,c in permutations(range(1,8),3):
    if a^b==c: continue
    fg.append(tuple(((a if i&1 else 0)^(b if i&2 else 0)^(c if i&4 else 0))-1 for i in range(1,8)))
direct("Fano, all legs 3",7,fano,fg,(3970,412339205,320948540924,28947932757044,619554790453300,3996499128438356,7992725443578852,4130241569501286,247455941126399))

pencil=[tuple(range(1,7))]+[(0,i) for i in range(1,7)]
direct("seven-leg optimizer, all legs 3",7,pencil,[(0,)+s for s in permutations(range(1,7))],
       (1702,170754431,135302487101,12453268774731,271411049577760,1779265486162348,3610667229345949,1890909876399461,114704136055316))

ag=[tuple(3*x+(m*x+b)%3 for x in range(3)) for m,b in product(range(3),repeat=2)]
ag+=[tuple(3*x+y for y in range(3)) for x in range(3)]
aff=[]
for a,b,c,d,e,f in product(range(3),repeat=6):
    if (a*d-b*c)%3:
        aff.append(tuple(3*((a*x+b*y+e)%3)+(c*x+d*y+f)%3 for x,y in product(range(3),repeat=2)))
direct("AG(2,3), all legs 3",9,ag,aff,(13447,95714157810,919961092349827,569185971818302221,69739633084793965446,2631639373842514958602,37342117428792778411582,216533973317795075782626,514809395740298645066487,461682282432830088004940,122437876822419084133119,4152638429164602418229))
```
