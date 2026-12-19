```python
from math import factorial, prod, gcd
from collections import defaultdict
from fractions import Fraction
import networkx as nx

# Ordinary Hall for width 3 -> 4, in transposed coordinates. Condition
# on the two bottom rows a,c. A source is (d-a-x,x,a); a target is
# (d-c-q-r,q,r,c). If a>=c, its entire neighborhood in this source
# slice is the integer interval r <= x <= d-a-q, clipped to support.
# Thus every conditional Hall cut can be checked in quadratic time:
# for each source interval I count target intervals contained in I.
# Disconnected source sets need no check since neighborhoods are intervals.
N = 132
fac = [factorial(i) for i in range(N+5)]

def dim2(t,d):
    l = len(t)
    v = [p+l-i-1 for i,p in enumerate(t)]
    n = fac[d]*prod(v[i]-v[j] for i in range(l) for j in range(i+1,l))
    z, rem = divmod(n,prod(fac[x] for x in v))
    assert not rem
    return z*z

def slices(d):
    A, B = {}, {}
    for a in range(1,d//3+1):
        A[a] = [dim2((d-a-x,x,a),d) for x in range(a,(d-a)//2+1)]
    for c in range(1,d//4+1):
        B[c] = [(q,r,dim2((d-c-q-r,q,r,c),d))
                for r in range(c,(d-c)//3+1)
                for q in range(r,(d-c-r)//2+1)]
    return A,B

def conditional(d,a,c,A,B,H,J):
    if a<c:
        return ("bottom",a,c)
    n = len(A)
    W = [[0]*n for _ in range(n)]
    for q,r,v in B:
        i,j = max(0,r-a), min(n-1,d-2*a-q)
        if i>j:
            return ("empty neighborhood",q,r)
        W[i][j] += v
    prefix=[0]
    for v in A:
        prefix.append(prefix[-1]+v)
    sums=[0]*n
    for i in range(n-1,-1,-1):
        z=0
        for j in range(i,n):
            sums[j]+=W[i][j]
            z+=sums[j]
            m=prefix[j+1]-prefix[i]
            if z*H>m*J:
                return ("interval",a+i,a+j,Fraction(z,J),Fraction(m,H))
    assert z==J
    return None

def quantile_edges(AA,BB):
    H,J=sum(AA.values()),sum(BB.values())
    a=c=1
    x,y=AA[a]*J,BB[c]*H
    while True:
        yield a,c
        w=min(x,y)
        x-=w
        y-=w
        if not x:
            a+=1
            if a>len(AA):
                assert c==len(BB) and not y
                break
            x=AA[a]*J
        if not y:
            c+=1
            y=BB[c]*H

first = {}
qs = qp = allpairs = acceptable = solved = 0
for d in range(4,N+1):
    A,B = slices(d)
    AA={a:sum(v) for a,v in A.items()}
    BB={c:sum(z for _,_,z in v) for c,v in B.items()}
    memo={}
    def test(a,c):
        if (a,c) not in memo:
            memo[a,c]=conditional(d,a,c,A[a],B[c],AA[a],BB[c])
        return memo[a,c]
    good=True
    for a,c in quantile_edges(AA,BB):
        bad=test(a,c)
        if bad:
            first.setdefault("quantile conditional obstruction",(d,a,c,bad))
            good=False
        qp+=1
    qs+=good
    # When a quantile coupling fails, do not infer Hall failure. Optimize
    # the coupling of bottom rows on all conditionally feasible pairs.
    # Also inspect every bottom pair on the small layers for diagnostics.
    if d<=60 or not good:
        H,J=sum(AA.values()),sum(BB.values())
        g=gcd(H,J)
        G=nx.DiGraph()
        for a,w in AA.items():
            G.add_edge("s",a,capacity=w*(J//g))
        for c,w in BB.items():
            G.add_edge(-c,"t",capacity=w*(H//g))
        total=H*(J//g)
        for a in A:
            for c in B:
                bad=test(a,c)
                if bad is None:
                    G.add_edge(a,-c,capacity=total+1)
                    acceptable+=1
                elif bad[0]=="interval":
                    first.setdefault("conditional cut beyond support",(d,a,c,bad))
                allpairs+=1
        val,(S,T)=nx.minimum_cut(G,"s","t")
        if val<total:
            X=sorted(a for a in A if a in S)
            Y=sorted(c for c in B if -c in S)
            first.setdefault("obstruction to bottom-first coupling",
                (d,X,Y,Fraction(sum(AA[a] for a in X),H),
                       Fraction(sum(BB[c] for c in Y),J)))
        else:
            solved+=1
    else:
        solved+=1
    if d in (34,60,90,N):
        print("through d =",d,"sizes solved bottom-first:",solved,
              "by quantiles alone:",qs,"quantile slice pairs:",qp,flush=True)
        print("first obstructions (none is a conjecture counterexample):",
              first,flush=True)
print("exhaustive bottom-pair classifications, feasible:",allpairs,acceptable)
```
