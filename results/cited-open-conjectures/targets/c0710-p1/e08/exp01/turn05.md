```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import json
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

S = (0,1,2,7,15,23,24,34,38,45,52,53,55)
M0 = (0,1,2,7,14,23,24,34,41,45,52,53,55)

def norm(J):
    d = gcd(*(j-J[0] for j in J[1:]))
    return tuple((j-J[0])//d for j in J)

def reflect(P):
    return tuple(P[-1]-n for n in reversed(P))

def copies(P):
    for d in range(1,56//P[-1]+1):
        for t in range(57-d*P[-1]):
            yield tuple(t+d*n for n in P)

def sixes(M):
    sums = {}
    for a,b in combinations(M,2):
        sums.setdefault(a+b,[]).append((a,b))
    return sorted(tuple(sorted(sum(C,()))) for G in sums.values() for C in combinations(G,3))

def twice(x,A,B):
    if x is None or x in (0,-A,-B):
        return None
    return (x*x-A*B)**2/(4*x*(x+A)*(x+B))

def infinite(x,A,B):
    h = twice(F(x),A,B)
    k = twice(h,A,B)
    return k is not None and k not in (0,-A,-B) and k != h

def certify(n,d,A,B):
    z = n*(n+A*d*d)*(n+B*d*d)
    if z>0 and (v:=isqrt(z))**2==z and infinite(F(n,d*d),A,B):
        return n,d,v

@lru_cache(None)
def four_cert(P):
    _,a,b,c = P
    A,B = a*(c-b),b*(c-a)
    if infinite(a*b,A,B):
        return a*b,1,a*b*c
    for d in (1,2,3,4):
        for lo,hi in ((-B*d*d,-A*d*d),(1,5000)):
            for n in range(lo,hi+1):
                if gcd(n,d)==1 and (w:=certify(n,d,A,B)):
                    return w

@lru_cache(None)
def six_cert(P):
    _,i,j,_,_,L = P
    A,B = i*(L-i),j*(L-j)
    u,v = L-2*i,L-2*j
    def search(A,B,seed=None):
        if seed:
            n,d = seed
            if w:=certify(n,d,A,B):
                return w
        for d in (1,2,3,4,5,7,8,11):
            for r in (0,-A,-B):
                for offset in range(1,6001):
                    for n in (r*d*d+offset,r*d*d-offset):
                        if gcd(n,d)==1 and (w:=certify(n,d,A,B)):
                            return w
    return search(A,B),search(A*v*v,B*u*u,((u*v)**2,2))

print("previous coverage survivor, sole sextet and its two (n,d,v) rank witnesses:",
      [(J,six_cert(norm(J))) for J in sixes(M0)],flush=True)

# Expand the conservative coverage guard only with patterns for which the
# second paper explicitly says its degree-at-most-two computation cannot run.
# For fixed base triple U, Lemma 18's three squareclasses are the pairwise
# products of (e-u), u in U. Two radicands generate a biquadratic extension
# iff both classes are nontrivial and distinct.
@lru_cache(None)
def sf(z):
    assert z
    out = -1 if z<0 else 1
    z = abs(z)
    p = 2
    while p*p <= z:
        while z%(p*p)==0:
            z//=p*p
        p+=1
    return out*z

def all_biquadratic(P):
    for U in combinations(P,3):
        V = [v for v in P if v not in U]
        C,D = ({sf((e-a)*(e-b)) for a,b in combinations(U,2)} for e in V)
        if 1 in C or 1 in D or C&D:
            return False
    return True

nc = [(0,1,2,6,10),(0,3,5,6,10),(0,2,4,5,11),(0,2,5,7,11),(0,1,5,8,11),
      (0,1,6,8,11),(0,1,2,7,12,15),(0,1,6,8,11,19,23),
      (0,1,3,11,17,22,23,30),(0,2,4,13,14,19,30,33,41),
      (0,2,7,14,17,24,37,40,43,48)]
old_ok = {norm(J) for J in combinations(S,5) if norm(J)[-1]<=18}
documented = {R for M in nc for J in combinations(M,5) if (P:=norm(J))[-1]<=18
              for R in (P,reflect(P))}
universe = {(0,*J,L) for L in range(4,19) for J in combinations(range(1,L),3)
            if gcd(*J,L)==1}
biquad = {P for P in universe if all_biquadratic(P)}
guard = old_ok|documented|biquad
print("short normalized quintets: total, all 90 biquadratic, enlarged guard:",
      len(universe),len(biquad),len(guard),flush=True)

six_universe = {(0,i,j,L-j,L-i,L) for L in range(5,57)
                for i,j in combinations(range(1,(L+1)//2),2) if gcd(i,j,L)==1}
path = Path('/tmp/rudin_sextet_sieve_ga_avdg_.json')
bad6 = set()
if path.is_file():
    rec=json.loads(path.read_text())
    assert len(rec)==2201 and all(not C for L,i,j,C in rec)
    bad6={(0,i,j,L-j,L-i,L) for L,i,j,_ in rec}
caps = ((4,3),(7,4),(10,4),(12,5),(15,5),(22,6),(26,7),(35,8),(40,9),(51,10),(52,11))
# All translates AND dilates of the high-step window bounds from Table 2.
windows={}
for L,h in caps:
    for d in range(1,56//h+1):
        for t in range(57-h*d):
            J=tuple(range(t,min(57,t+L*d),d))
            if len(J)>h:
                windows[J]=min(h,windows.get(J,13))
card=CardEnc.equals(list(range(1,58)),13,encoding=EncType.seqcounter)
def run(no_sixes):
    with Solver(name='cadical195',bootstrap_with=card.clauses) as sol:
        sol.add_clause([1])
        def block(P):
            for J in copies(P):
                sol.add_clause([-1-n for n in J])
        for P in sorted(universe-guard):
            block(P)
        for P in sorted(six_universe if no_sixes else bad6):
            block(P)
        sol.set_phases([n+1 if n in M0 else -(n+1) for n in range(57)])
        skipped4,skipped6,added_caps=set(),set(),set()
        for attempt in range(1,2001):
            if not sol.solve():
                print("guarded UNSAT; all sextets forbidden?",no_sixes,"attempt",attempt,
                      "quartet/sextet shapes skipped only for missing witnesses:",
                      len(skipped4),len(skipped6),flush=True)
                return False
            M=tuple(sorted(v-1 for v in sol.get_model() if 1<=v<=57))
            assert len(M)==13 and M[0]==0
            m=set(M)
            dense={norm(tuple(V)) for J,h in windows.items()
                   if len(H:=tuple(n for n in J if n in m))>h
                   for V in combinations(H,h+1)}
            if dense:
                assert not dense&added_caps
                added_caps.update(dense)
                for P in sorted(dense): block(P)
                continue
            quartets={norm(J) for J in combinations(M,4)}
            miss4={P for P in quartets if four_cert(P) is None}
            if miss4:
                assert not miss4&skipped4
                skipped4.update(miss4)
                for P in sorted(miss4): block(P)
                continue
            ss=sixes(M)
            miss6={norm(J) for J in ss if None in six_cert(norm(J))}
            if miss6:
                assert not miss6&skipped6
                skipped6.update(miss6)
                for P in sorted(miss6): block(P)
                continue
            print("guarded SAT survivor:",M,"attempt",attempt,flush=True)
            print("sextets and certified positive-rank witnesses:",
                  [(J,six_cert(norm(J))) for J in ss])
            print("715 positive-rank quartets; distinct quartet shapes:",len(quartets))
            print("short quintets and reasons for allowing them:",[
                (J,P,"old mask" if P in old_ok else "published NC" if P in documented
                 else "all 90 biquadratic")
                for J in combinations(M,5) if (P:=norm(J))[-1]<=18],flush=True)
            return True
        print("guarded iteration limit, forbid all sextets:",no_sixes,flush=True)
        return False

if not run(True):
    run(False)
```
