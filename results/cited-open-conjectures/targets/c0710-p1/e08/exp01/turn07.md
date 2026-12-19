```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod
from sympy import factorint
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def insert(D,z):
    while z:
        j=z.bit_length()-1
        if j not in D:
            D[j]=z
            return
        z ^= D[j]

def lc(n,p):
    assert n
    b=0
    while n%p==0:
        n//=p
        b ^= 1
    return 4*b+(n%8)//2 if p==2 else 2*b+int(pow(n%p,(p-1)//2,p)!=1)

def upper(A,B):
    roots=(0,-A,-B)
    G=(-1,*sorted(map(int,factorint(2*A*B*(B-A)))))
    m=len(G)
    D={}
    insert(D,1|(1<<m))
    trace=[]
    for p in G[1:]:
        w=3 if p==2 else 2
        E={}
        for r in roots:
            z=[r-s if r!=s else prod(r-t for t in roots if t!=r) for s in roots[:2]]
            insert(E,lc(z[0],p)|(lc(z[1],p)<<w))
        def acc(z):
            if 0 not in z:
                a,b,c=(lc(t,p) for t in z)
                if a^b^c==0:
                    insert(E,a|(b<<w))
        if p==2:
            for u in (1,3,5,7):
                acc([u-4*s for s in roots])
        for k in range(32):
            if len(E)==w: break
            for r in roots:
                for u in range(1,8 if p==2 else p):
                    if u%p: acc([r+u*p**k-s for s in roots])
                    if len(E)==w: break
                if len(E)==w: break
        assert len(E)==w
        z=[lc(g,p) for g in G]
        cols=z+[v<<w for v in z]
        for h in range(1,1<<(2*w)):
            if all((h&v).bit_count()%2==0 for v in E.values()):
                insert(D,sum(((h&v).bit_count()%2)<<j for j,v in enumerate(cols)))
        trace.append((p,len(D)))
    return 2*m-len(D)-2,trace

# Is the length-54 exclusion already forced by the six boundary indices?
# Table 2 gives at most ten hits in either length-51 end window at high step.
forced=(0,1,2,51,52,53)
for Q in combinations(forced,4):
    a,b,c=(n-Q[0] for n in Q[1:])
    if c!=a+b: continue
    A,B=a*a,b*b
    r,tr=upper(A,B)
    if r==0:
        reductions=[]
        g=0
        for p in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71):
            if A*B*(B-A)%p==0: continue
            nr=1+sum(sum(y*y%p==x*(x+A)*(x+B)%p for y in range(p))
                     for x in range(p))
            reductions.append((p,nr))
            g=gcd(g,nr)
            if g==8: break
        # For four positive hits with x=(a_start/q)>0 at the local anchor,
        # the cubic point has coordinate ab+abc/x, strictly greater than ab.
        print("forced rank-zero quartet:",Q,"(A,B)",(A,B),"trace",tr,
              "torsion gcd",g,"reductions",reductions,flush=True)
        if g==8:
            print("all finite torsion abscissae:",sorted({0,-A,-B,a*b,-a*b}),
                  "necessary abscissa >",a*b,flush=True)

def norm(J):
    d=gcd(*(n-J[0] for n in J[1:]))
    return tuple((n-J[0])//d for n in J)

def reflect(P):
    return tuple(P[-1]-n for n in reversed(P))

def copies(P,L):
    for d in range(1,L//P[-1]+1):
        for t in range(L+1-d*P[-1]):
            yield tuple(t+d*n for n in P)

def twice(x,A,B):
    if x is None or x in (0,-A,-B): return None
    return (x*x-A*B)**2/(4*x*(x+A)*(x+B))

def infinite(x,A,B):
    h=twice(F(x),A,B)
    k=twice(h,A,B)
    return k is not None and k not in (0,-A,-B) and k!=h

@lru_cache(None)
def four_cert(P):
    _,a,b,c=P
    A,B=a*(c-b),b*(c-a)
    if infinite(a*b,A,B): return a*b,1,a*b*c
    if upper(A,B)[0]==0: return None
    for d in (1,2,3,4,5,7):
        for r in (0,-A,-B):
            for e in range(1,5001):
                for n in (r*d*d-e,r*d*d+e):
                    if gcd(n,d)!=1: continue
                    f=n*(n+A*d*d)*(n+B*d*d)
                    if f>0 and (v:=isqrt(f))**2==f and infinite(F(n,d*d),A,B):
                        return n,d,v

caps=((4,3),(10,4),(12,5),(15,5),(22,6),(26,7),(35,8),(40,9),(51,10),(52,11))
nc12={(0,1,2,6,10),(0,3,5,6,10),(0,2,4,5,11),(0,2,5,7,11),
      (0,1,5,8,11),(0,1,6,8,11)}
nc12 |= {reflect(P) for P in list(nc12)}
paper5={(0,1,2,4,7),(0,1,2,5,7),(0,1,3,7,8),(0,1,4,7,8),(0,1,2,9,11),
        (0,13,24,33,49)}
paper5 |= {reflect(P) for P in list(paper5)}
short_forbid=paper5|{P for l in range(4,12) for J in combinations(range(1,l),3)
                      if gcd(*J,l)==1 and (P:=(0,*J,l)) not in nc12}
oldS=(0,1,2,7,15,23,24,34,38,45,52,53,55)
oldshort={norm(J) for J in combinations(oldS,5) if norm(J)[-1]<=18}

# Try to certify a survivor that is immune even to improving the ranks:
# it has no three disjoint pairs of equal sum whatsoever. A failed
# point search is only a guard on witness selection, never an exclusion.
def search(N):
    L=N-1
    b=CardEnc.equals(list(range(1,N+1)),13,encoding=EncType.seqcounter)
    with Solver(name='cadical195',bootstrap_with=b.clauses) as s:
        s.add_clause([1])
        s.add_clause([N])
        def block(P):
            for C in copies(P,L):
                s.add_clause([-1-n for n in C])
        for P in sorted(short_forbid): block(P)
        for l in range(5,L+1):
            for i,j in combinations(range(1,(l+1)//2),2):
                if gcd(l,i,j)==1: block((0,i,j,l-j,l-i,l))
        # Incrementally add only violated cap patterns and quartet guards.
        windows={}
        for l,h in caps:
            for d in range(1,L//h+1):
                for t in range(N-h*d):
                    J=tuple(range(t,min(N,t+l*d),d))
                    windows[J]=min(h,windows.get(J,13))
        for it in range(1,1001):
            if not s.solve():
                print("no fully certified sextet-free witness in this guarded search",N,it,
                      flush=True)
                return False
            M=tuple(sorted(v-1 for v in s.get_model() if 1<=v<=N))
            m=set(M)
            fail={norm(V) for J,h in windows.items()
                  if len(H:=tuple(n for n in J if n in m))>h for V in combinations(H,h+1)}
            if fail:
                for P in sorted(fail): block(P)
                continue
            q4={norm(J) for J in combinations(M,4)}
            fail={P for P in q4 if four_cert(P) is None}
            if fail:
                for P in sorted(fail): block(P)
                continue
            pair_sums=[a+b for a,b in combinations(M,2)]
            assert max(pair_sums.count(t) for t in set(pair_sums))<=2
            print("sextet-free survivor:",M,"length",N,"iterations",it,flush=True)
            print("all 715 quartet ranks positive; number of distinct shapes:",len(q4))
            H=[(J,norm(J)) for J in combinations(M,5) if norm(J)[-1]<=18]
            print("all short quintets:",H)
            print("short shapes not already witnessed on original mask:",
                  sorted({P for J,P in H}-oldshort),flush=True)
            return True
        print("guarded search iteration limit",N,flush=True)
        return False

for N in (55,56,57):
    if search(N): break
```
