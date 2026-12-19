```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
import json
from sympy import factorint, Poly, symbols
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def insert(D,z):
    while z:
        j=z.bit_length()-1
        if j not in D:
            D[j]=z
            return
        z ^= D[j]

@lru_cache(None)
def primes(n):
    return tuple(map(int,factorint(n)))

def lc(n,p):
    assert n
    v=0
    while n%p==0:
        n//=p
        v^=1
    return 4*v+(n%8)//2 if p==2 else 2*v+int(pow(n%p,(p-1)//2,p)!=1)

@lru_cache(None)
def perp(w,L):
    return tuple(h for h in range(1,1<<(2*w)) if
                 all((h&v).bit_count()%2==0 for v in L))

@lru_cache(None)
def upper(A,B):
    G=(-1,)+tuple(sorted({2,*primes(A),*primes(B),*primes(B-A)}))
    m=len(G)
    D={}
    insert(D,1|(1<<m))
    roots=(0,-A,-B)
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
        pk=1
        for _ in range(33):
            if len(E)==w: break
            for r in roots:
                for u in range(1,8 if p==2 else p):
                    if u%p: acc([r+u*pk-s for s in roots])
                    if len(E)==w: break
                if len(E)==w: break
            pk*=p
        assert len(E)==w
        c=[lc(g,p) for g in G]
        cols=c+[v<<w for v in c]
        for h in perp(w,tuple(sorted(E.values()))):
            insert(D,sum(((h&v).bit_count()%2)<<j for j,v in enumerate(cols)))
    return 2*m-len(D)-2

def twice(x,A,B):
    if x is None or x in (0,-A,-B):
        return None
    return (x*x-A*B)**2/(4*x*(x+A)*(x+B))

def infinite(x,A,B):
    h=twice(F(x),A,B)
    k=twice(h,A,B)
    return k is not None and k not in (0,-A,-B) and k!=h

def sq(z):
    z=F(z)
    if z<0: return None
    a,b=isqrt(z.numerator),isqrt(z.denominator)
    if a*a==z.numerator and b*b==z.denominator: return F(a,b)

T=symbols('T')
@lru_cache(None)
def tors_x(A,B):
    roots=(0,-A,-B)
    xs=set(map(F,roots))
    level=xs.copy()
    for _ in range(2):
        new=set()
        for x in level:
            a,b,c=(sq(x-r) for r in roots)
            if None not in (a,b,c):
                for v in (b,-b):
                    for w in (c,-c):
                        new.add(x+a*v+a*w+v*w)
        level=new-xs
        xs.update(new)
    for p in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71):
        if A*B*(B-A)%p:
            nr=p+1+sum(0 if not z else (1 if pow(z,(p-1)//2,p)==1 else -1)
                       for k in range(p) for z in [k*(k+A)*(k+B)%p])
            if nr%3: break
    else:
        for t in Poly(3*T**4+4*(A+B)*T**3+6*A*B*T*T-(A*B)**2,T).ground_roots():
            x=F(int(t.p),int(t.q))
            if sq(x*(x+A)*(x+B)) is not None:
                xs.add(x)
                for r in roots:
                    xs.add(r+F(prod(r-s for s in roots if s!=r),x-r))
    assert 4+2*(len(xs)-3) in (4,8,12,16)
    return xs

bad4=set()
four_positive=[]
for L in range(3,57):
    for i,j in combinations(range(1,L),2):
        if gcd(i,j,L)!=1: continue
        A,B=i*(L-j),j*(L-i)
        if infinite(i*j,A,B) or upper(A,B)!=0: continue
        P=(0,i,j,L)
        # For four positive hits at x=a/q, X=ij+ijL/x and
        # Y=ijL*sqrt(x(x+i)(x+j)(x+L))/x^2.
        slopes=set()
        for h in tors_x(A,B):
            if h<=i*j: continue
            x=F(i*j*L,h-i*j)
            if all(sq((x+n)/x) is not None for n in P):
                slopes.add(x)
        if not slopes:
            bad4.add(P)
        else:
            four_positive.append((P,sorted(slopes)))

path=Path('/tmp/rudin_sextet_sieve_ga_avdg_.json')
if path.is_file():
    rec=json.loads(path.read_text())
    assert len(rec)==2201 and all(not C for L,i,j,C in rec)
    bad6={(0,i,j,L-j,L-i,L) for L,i,j,_ in rec}
else:
    bad6=set()
    for L in range(5,57):
        for i,j in combinations(range(1,(L+1)//2),2):
            if gcd(i,j,L)!=1: continue
            A,B=i*(L-i),j*(L-j)
            u,v=L-2*i,L-2*j
            C,D=A*v*v,B*u*u
            if upper(A,B)==0 or (not infinite(F((u*v)**2,4),C,D) and upper(C,D)==0):
                bad6.add((0,i,j,L-j,L-i,L))
assert len(bad6)==2201
print("exact zero-positive-slope quartet shapes:",len(bad4),
      "other rank-zero quartet slopes:",four_positive,flush=True)

# These are explicit complete results in sections 5.1 and 7, not guesses about
# membership of other short quintets in the unavailable 1,048-shape list.
paper5={(0,1,2,4,7),(0,1,2,5,7),(0,1,3,7,8),(0,1,4,7,8),
        (0,1,2,9,11),(0,13,24,33,49)}
paper5|={tuple(P[-1]-n for n in reversed(P)) for P in list(paper5)}

# Direct small-step check, independent of the earlier million-step sweep.
# In a 13-hit block rooted at w^2, (w+12)^2-w^2 <= 56q.
nstart=0
small=[]
for q in range(1,169):
    for w in range(0,(56*q-144)//24+1):
        nstart+=1
        H=tuple(n for n in range(57) if isqrt(z:=w*w+q*n)**2==z)
        if len(H)>=13: small.append((q,w,H))
print("q<=168 starts allowed by 13-hit endpoint inequality:",nstart,"wins:",small,flush=True)

caps=((4,3),(10,4),(12,5),(15,5),(22,6),(26,7),(35,8),(40,9),(51,10),(52,11))
def copies(P,N):
    for d in range(1,(N-1)//P[-1]+1):
        for t in range(N-d*P[-1]):
            yield tuple(t+d*n for n in P)

def sixes(M):
    G={}
    for a,b in combinations(M,2): G.setdefault(a+b,[]).append((a,b))
    return sorted(tuple(sorted(sum(C,()))) for g in G.values() for C in combinations(g,3))

def run(N):
    # N is the exact length from first to thirteenth hit. Fix both endpoints.
    # A dilated subwindow has step dq. Removing square common factors divides
    # dq by a divisor of d (gcd(a+qt,q)=1), so its new step is still >=q.
    # Thus the complete small-step lists in Table 2 apply as strict caps.
    cnf=CardEnc.equals(list(range(1,N+1)),13,encoding=EncType.seqcounter)
    top=cnf.nv
    windows={}
    for L,h in caps:
        for d in range(1,(N-1)//h+1):
            for t in range(N-h*d):
                J=tuple(range(t,min(t+L*d,N),d))
                if len(J)>h:
                    windows[J]=min(h,windows.get(J,13))
    # For nearly full windows it is cheaper to count hits in the complement,
    # because the total number of hits is fixed at 13.
    allset=set(range(N))
    with Solver(name='cadical195',bootstrap_with=cnf.clauses) as sol:
        sol.add_clause([1])
        sol.add_clause([N])
        for J,h in sorted(windows.items()):
            if len(J)>N//2:
                C=sorted(n+1 for n in allset.difference(J))
                if len(C)<13-h:
                    sol.add_clause([])
                    continue
                enc=CardEnc.atleast(C,13-h,top_id=top,encoding=EncType.seqcounter)
            else:
                enc=CardEnc.atmost([n+1 for n in J],h,top_id=top,encoding=EncType.seqcounter)
            top=max(top,enc.nv)
            sol.append_formula(enc.clauses)
        for label,patterns in (("paper windows",set()),("+ rank-zero quartets",bad4),
                               ("+ six published quintet shapes and reflections",paper5),
                               ("+ rank-zero sextets",bad6)):
            count=0
            for P in sorted(patterns):
                for J in copies(P,N):
                    sol.add_clause([-1-n for n in J])
                    count+=1
            if not sol.solve():
                print("length",N,label,"UNSAT; newest forbidden copies",count,flush=True)
                break
            M=tuple(sorted(v-1 for v in sol.get_model() if 1<=v<=N))
            assert len(M)==13 and M[0]==0 and M[-1]==N-1
            print("length",N,label,"SAT",M,"symmetric sextet count",len(sixes(M)),flush=True)

for N in range(53,58):
    run(N)
```
