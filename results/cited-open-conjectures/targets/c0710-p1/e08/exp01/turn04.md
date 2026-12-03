```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
import json
from sympy import factorint
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

S = (0,1,2,7,15,23,24,34,38,45,52,53,55)
def norm(J):
    t = J[0]
    d = gcd(*(j-t for j in J[1:]))
    return tuple((j-t)//d for j in J)

def reflect(P):
    return tuple(P[-1]-v for v in reversed(P))

def copies(P):
    for d in range(1,56//P[-1]+1):
        for t in range(57-d*P[-1]):
            yield tuple(t+d*n for n in P)

def symmetric_sixes(M):
    groups = {}
    for a,b in combinations(M,2):
        groups.setdefault(a+b,[]).append((a,b))
    return sorted(tuple(sorted(sum(C,()))) for G in groups.values() for C in combinations(G,3))

def twice(x,A,B):
    if x is None or x in (0,-A,-B):
        return None
    return (x*x-A*B)**2/(4*x*(x+A)*(x+B))

def infinite(x,A,B):
    h = twice(F(x),A,B)
    k = twice(h,A,B)
    return k is not None and k not in (0,-A,-B) and k != h

def put(D,z):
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
        v ^= 1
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
    put(D,1|(1<<m))
    for p in G[1:]:
        w=3 if p==2 else 2
        E={}
        roots=(0,-A,-B)
        for r in roots:
            z=[r-s if r!=s else prod(r-t for t in roots if r!=t) for s in roots[:2]]
            put(E,lc(z[0],p)|(lc(z[1],p)<<w))
        def acc(z):
            if 0 not in z:
                a,b,c=(lc(t,p) for t in z)
                if a^b^c==0:
                    put(E,a|(b<<w))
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
            put(D,sum(((h&v).bit_count()%2)<<j for j,v in enumerate(cols)))
    return 2*m-len(D)-2

def make_bad6():
    path=Path('/tmp/rudin_sextet_sieve_ga_avdg_.json')
    if path.is_file():
        rec=json.loads(path.read_text())
        assert len(rec)==2201 and all(not slopes for L,i,j,slopes in rec)
        return {(0,i,j,L-j,L-i,L) for L,i,j,_ in rec}
    out=set()
    for L in range(5,57):
        for i,j in combinations(range(1,(L+1)//2),2):
            if gcd(L,i,j)!=1: continue
            A,B=i*(L-i),j*(L-j)
            u,v=L-2*i,L-2*j
            C,D=A*v*v,B*u*u
            if upper(A,B)==0 or (not infinite(F((u*v)**2,4),C,D) and upper(C,D)==0):
                out.add((0,i,j,L-j,L-i,L))
    return out

bad6=make_bad6()
assert len(bad6)==2201
# Reconstruct the verified quartet exclusions independently. Only the standard
# point being torsion can leave rank zero. Its x-coordinate is ab.
bad4=set()
unresolved4=set()
for L in range(3,57):
    for a,b in combinations(range(1,L),2):
        if gcd(a,b,L)!=1: continue
        A,B=a*(L-b),b*(L-a)
        if not infinite(a*b,A,B):
            if upper(A,B)==0:
                bad4.add((0,a,b,L))
            else:
                unresolved4.add((0,a,b,L))
# These rank-zero quartets have no arbitrarily large primitive steps. For a
# symmetric quartet any extra torsion solutions have a zero term (Cor. 12);
# the nonsymmetric torsion case is likewise q=1 up to reversal (Remark 10).
print("rank-zero quartet shapes, copies, upper-positive shapes with torsion standard point:",
      len(bad4),sum(1 for P in bad4 for _ in copies(P)),len(unresolved4),flush=True)

@lru_cache(None)
def quartet_point(P):
    _,a,b,c=P
    A,B=a*(c-b),b*(c-a)
    if infinite(a*b,A,B):
        return (a*b,1,a*b*c)
    if P in bad4:
        return None
    for d in range(1,17):
        for lo,hi in ((-B*d*d,-A*d*d),(1,10000 if d==1 else 2500)):
            for n in range(lo,hi+1):
                if gcd(n,d)!=1: continue
                z=n*(n+A*d*d)*(n+B*d*d)
                if z>0 and (v:=isqrt(z))**2==z and infinite(F(n,d*d),A,B):
                    return n,d,v
    return None

old_ok={norm(J) for J in combinations(S,5) if norm(J)[-1]<=18}
# These are explicitly NC tuples in Table 1, or exceptions explicitly named
# in its accompanying footnote. By the paper's recursion their five-subsets
# are unclassified by that paper, not necessarily by some independent sieve.
nc=[
    (0,1,2,6,10),(0,3,5,6,10),(0,2,4,5,11),(0,2,5,7,11),(0,1,5,8,11),(0,1,6,8,11),
    (0,1,2,7,12,15),(0,1,6,8,11,19,23),(0,1,3,11,17,22,23,30),
    (0,2,4,13,14,19,30,33,41),(0,2,7,14,17,24,37,40,43,48)]
paper_open={}
for C in nc:
    for J in combinations(C,5):
        P=norm(J)
        if P[-1]<=18:
            paper_open.setdefault(P,(C,J,False))
            paper_open.setdefault(reflect(P),(C,J,True))

short_universe={P for L in range(4,19) for ins in combinations(range(1,L),3)
                for P in [(0,*ins,L)] if gcd(*P[1:])==1}
caps=((4,3),(7,4),(10,4),(12,5),(15,5),(22,6),(26,7),(35,8),(40,9),(51,10),(52,11))
print("short-pattern universe, witnessed-on-S guard, enlarged guard:",
      len(short_universe),len(old_ok),len(old_ok|paper_open.keys()),flush=True)
card=CardEnc.equals(list(range(1,58)),13,encoding=EncType.seqcounter)
def run(guard,label):
    with Solver(name='cadical195',bootstrap_with=card.clauses) as sol:
        sol.add_clause([1])
        def block(P):
            for J in copies(P):
                sol.add_clause([-1-n for n in J])
        for P in sorted(bad4|bad6):
            block(P)
        if guard is not None:
            for P in sorted(short_universe-guard):
                block(P)
        sol.set_phases([n+1 if n in S else -(n+1) for n in range(57)])
        capblocked=set()
        searchonly=set()
        print("search:",label,flush=True)
        for iteration in range(1,1501):
            if not sol.solve():
                print("UNSAT under this guard; blocked solely for missing point certificates:",
                      len(searchonly),"iterations",iteration,flush=True)
                return False
            M=tuple(sorted(v-1 for v in sol.get_model() if 1<=v<=57))
            assert len(M)==13 and M[0]==0
            # Normalize each dense subwindow before imposing its paper bound.
            fail=set()
            for L,h in caps:
                for k in range(13-h):
                    J=M[k:k+h+1]
                    if J[-1]-J[0]<L:
                        fail.add(norm(J))
            if fail:
                assert not fail & capblocked
                capblocked.update(fail)
                for P in sorted(fail): block(P)
                continue
            q4={norm(J) for J in combinations(M,4)}
            missing={P for P in q4 if quartet_point(P) is None}
            if missing:
                assert not missing & searchonly
                searchonly.update(missing)
                for P in sorted(missing): block(P)
                continue
            assert not any(norm(J) in bad6 for J in symmetric_sixes(M))
            print("SAT survivor",M,"iteration",iteration,"all 715 quartets certified positive rank",
                  "distinct quartet shapes",len(q4),flush=True)
            print("symmetric sextets:",symmetric_sixes(M))
            short=[(J,norm(J)) for J in combinations(M,5) if norm(J)[-1]<=18]
            print("short quintets (indices, shape, evidence):",
                  [(J,P,"old mask" if P in old_ok else paper_open.get(P,"unclassified here"))
                   for J,P in short],flush=True)
            return True
        print("iteration limit under",label,flush=True)
        return False

found=run(old_ok|paper_open.keys(),"documented open quintets plus old mask shapes")
if not found:
    run(None,"certified rank-zero quartets and sextets, without any short-quintet assumptions")
```
