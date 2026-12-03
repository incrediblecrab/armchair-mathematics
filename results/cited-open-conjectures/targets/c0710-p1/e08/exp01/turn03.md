```python
from itertools import combinations
from functools import lru_cache
from fractions import Fraction as F
from math import gcd, isqrt
from collections import Counter
from pathlib import Path
import json
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

S = (0,1,2,7,15,23,24,34,38,45,52,53,55)
def norm(I):
    t = I[0]
    d = gcd(*(n-t for n in I[1:]))
    return tuple((n-t)//d for n in I)

def copies(P):
    for d in range(1,56//P[-1]+1):
        for t in range(57-d*P[-1]):
            yield tuple(t+d*n for n in P)

def triples(I):
    by_sum = {}
    for a,b in combinations(I,2):
        by_sum.setdefault(a+b,[]).append((a,b))
    return sorted(tuple(sorted(k for pair in group for k in pair))
                  for pairs in by_sum.values() for group in combinations(pairs,3))

def twice(x,A,B):
    if x is None or x*(x+A)*(x+B)==0:
        return None
    return (x*x-A*B)**2/(4*x*(x+A)*(x+B))

def infinite(x,A,B):
    # With full rational 2-torsion the torsion exponent divides 8 or 6.
    h = twice(F(x),A,B)
    k = twice(h,A,B)
    return k is not None and k not in (0,-A,-B) and k != h

@lru_cache(None)
def quartet_point(P):
    _,a,b,c = P
    A,B = a*(c-b),b*(c-a)
    if infinite(a*b,A,B):
        return a*b, a*b*c
    for x in range(-min(B,4000),2001):
        f = x*(x+A)*(x+B)
        if f>0 and (y:=isqrt(f))**2==f and infinite(x,A,B):
            return x,y
    return None

def rankzero_sextets():
    # Use only the exact file produced by the preceding experiment if retained.
    path = Path('/tmp/rudin_sextet_sieve_ga_avdg_.json')
    if path.is_file():
        rec = json.loads(path.read_text())
        assert len(rec)==2201 and all(not slopes for L,i,j,slopes in rec)
        return {(0,i,j,L-j,L-i,L) for L,i,j,slopes in rec}

    from sympy import factorint
    @lru_cache(None)
    def primes(n):
        return tuple(map(int,factorint(n)))
    def put(D,x):
        while x:
            k=x.bit_length()-1
            if k not in D:
                D[k]=x
                break
            x ^= D[k]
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
                z=[r-s if r!=s else (r-roots[(j+1)%3])*(r-roots[(j+2)%3])
                   for j,s in enumerate(roots[:2])]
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
                        if u%p:
                            acc([r+u*pk-s for s in roots])
                        if len(E)==w: break
                    if len(E)==w: break
                pk*=p
            assert len(E)==w
            c=[lc(g,p) for g in G]
            cols=c+[v<<w for v in c]
            for h in perp(w,tuple(sorted(E.values()))):
                put(D,sum(((h&v).bit_count()%2)<<j for j,v in enumerate(cols)))
        return 2*m-len(D)-2
    Pset=set()
    for L in range(5,57):
        for i,j in combinations(range(1,(L+1)//2),2):
            if gcd(L,i,j)!=1: continue
            A,B=i*(L-i),j*(L-j)
            u,v=L-2*i,L-2*j
            C,D=A*v*v,B*u*u
            if upper(A,B)==0 or (not infinite(F((u*v)**2,4),C,D) and upper(C,D)==0):
                Pset.add((0,i,j,L-j,L-i,L))
    assert len(Pset)==2201
    return Pset

bad6 = rankzero_sextets()
short_ok = {P for J in combinations(S,5) if (P:=norm(J))[-1]<=18}
print("old mask's now-excluded sextets:",[J for J in triples(S) if norm(J) in bad6])
print("permitted oriented short quintets:",sorted(short_ok),flush=True)

# Look for a survivor of the combined coverage, without needing the unpublished
# earlier lists: disallow EVERY short quintet except ones certified safe on S.
# This is a stronger filter, so SAT gives a witness; UNSAT here is inconclusive.
sol = Solver(name='cadical195')
card = CardEnc.equals(list(range(1,58)),13,encoding=EncType.seqcounter)
for clause in card.clauses:
    sol.add_clause(clause)
sol.add_clause([1])
def forbid(J):
    sol.add_clause([-1-n for n in J])
n6=0
for P in sorted(bad6):
    for J in copies(P):
        forbid(J)
        n6+=1
assert n6==40233
n5=0
for L in range(4,19):
    for inner in combinations(range(1,L),3):
        P=(0,*inner,L)
        if gcd(*P[1:])==1 and P not in short_ok:
            for J in copies(P):
                forbid(J)
                n5+=1
print("clauses from sextets and conservative short-quintet filter:",n6,n5,flush=True)

# Impose only sound consequences of Tables 1(S), 2 for an unswept primitive
# progression. All complete Table 2 lists have small steps. For lengths 11,12
# use only the unconditional 5-hit bound.
caps=((4,3),(7,4),(10,4),(12,5),(15,5),(22,6),(26,7),(35,8),(40,9),(51,10),(52,11))
sol.set_phases([n+1 if n in S else -(n+1) for n in range(57)])
blocked4=set()
for attempt in range(1,2001):
    if not sol.solve():
        print("UNSAT for the conservative witness search, not necessarily for true coverage")
        break
    M=tuple(sorted(v-1 for v in sol.get_model() if 1<=v<=57))
    assert len(M)==13 and M[0]==0
    violations={M[k:k+h+1] for L,h in caps for k in range(13-h)
                if M[k+h]-M[k]<L}
    for V in violations:
        for J in copies(norm(V)):
            forbid(J)
    if violations:
        continue
    missing={P for J in combinations(M,4) if quartet_point(P:=norm(J)) is None}
    if missing:
        assert not missing & blocked4
        blocked4.update(missing)
        for P in missing:
            for J in copies(P):
                forbid(J)
        continue
    print("SAT survivor:",M,"attempt:",attempt,"additional blocked quartet shapes:",len(blocked4))
    print("all symmetric sextets (indices,normalized):",[(J,norm(J)) for J in triples(M)])
    print("all short quintets (indices,normalized):",
          [(J,norm(J)) for J in combinations(M,5) if norm(J)[-1]<=18])
    print("quartets with individually certified infinite-order point:",
          sum(quartet_point(norm(J)) is not None for J in combinations(M,4)))
    assert not any(norm(J) in bad6 for J in triples(M))
    break
else:
    print("conservative witness search reached its iteration limit")
sol.delete()
```
