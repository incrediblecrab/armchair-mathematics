```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import json

S = (0,1,2,7,15,23,24,34,38,45,52,53,55)
def norm(J):
    d = gcd(*(j-J[0] for j in J[1:]))
    return tuple((j-J[0])//d for j in J)

def reflect(P):
    return tuple(P[-1]-v for v in reversed(P))

def copies(P):
    for d in range(1,56//P[-1]+1):
        for t in range(57-d*P[-1]):
            yield tuple(t+d*v for v in P)

def mask(J):
    return sum(1<<j for j in J)

def bits(z):
    while z:
        a = z & -z
        yield a.bit_length()-1
        z ^= a

def twice(x,A,B):
    if x is None or x in (0,-A,-B):
        return None
    return (x*x-A*B)**2/(4*x*(x+A)*(x+B))

def infinite(x,A,B):
    h = twice(F(x),A,B)
    k = twice(h,A,B)
    return k is not None and k not in (0,-A,-B) and k != h

def certify(n,d,A,B):
    if gcd(n,d)!=1:
        return None
    f = n*(n+A*d*d)*(n+B*d*d)
    if f>0 and (v:=isqrt(f))**2==f and infinite(F(n,d*d),A,B):
        return n,d,v

def small_point(A,B):
    for d in (1,2,3,4,5):
        for r in (0,-A,-B):
            for n in range(r*d*d-1750,r*d*d+1751):
                if P:=certify(n,d,A,B):
                    return P

@lru_cache(None)
def four_cert(P):
    _,i,j,L = P
    A,B = i*(L-j),j*(L-i)
    if infinite(i*j,A,B):
        return i*j,1,i*j*L
    return small_point(A,B)

@lru_cache(None)
def six_cert(P):
    _,i,j,_,_,L = P
    A,B = i*(L-i),j*(L-j)
    u,v = L-2*i,L-2*j
    C,D = A*v*v,B*u*u
    second = certify((u*v)**2,2,C,D) if u*v%2 else certify((u*v//2)**2,1,C,D)
    return small_point(A,B), second or small_point(C,D)

def sixes(M):
    groups = {}
    for a,b in combinations(M,2):
        groups.setdefault(a+b,[]).append((a,b))
    return sorted(tuple(sorted(sum(C,()))) for pairs in groups.values()
                  for C in combinations(pairs,3))

oldshort = {norm(J) for J in combinations(S,5) if norm(J)[-1]<=18}
@lru_cache(None)
def short(J):
    P = norm(J)
    return P if P[-1]<=18 else None

# Rank-positive certificates for every quartet are a witness-selection guard;
# a failed bounded search is never used to prove an arithmetic exclusion.
guard4 = {(0,i,j,L) for L in range(3,57) for i,j in combinations(range(1,L),2)
          if gcd(i,j,L)==1 and four_cert((0,i,j,L)) is None}
path = Path('/tmp/rudin_sextet_sieve_ga_avdg_.json')
bad6 = {(0,1,15,38,52,53)}
if path.is_file():
    rec = json.loads(path.read_text())
    assert len(rec)==2201 and all(not C for L,i,j,C in rec)
    bad6 = {(0,i,j,L-j,L-i,L) for L,i,j,_ in rec}
    assert sum(1 for P in bad6 for _ in copies(P))==40233
    path.unlink()

nc = {(0,1,2,6,10),(0,3,5,6,10),(0,2,4,5,11),
      (0,2,5,7,11),(0,1,5,8,11),(0,1,6,8,11)}
nc |= {reflect(P) for P in list(nc)}
pub = {(0,1,2,4,7),(0,1,2,5,7),(0,1,3,7,8),(0,1,4,7,8),
       (0,1,2,9,11),(0,13,24,33,49)}
pub |= {reflect(P) for P in list(pub)}
pub |= {(0,*J,L) for L in range(4,12) for J in combinations(range(1,L),3)
        if gcd(*J,L)==1 and (0,*J,L) not in nc}

constraints = {}
for P in guard4|bad6|pub:
    for J in copies(P):
        constraints[mask(J)] = len(P)-1
for L,h in ((4,3),(10,4),(12,5),(15,5),(22,6),(26,7),(35,8),(40,9),(51,10),(52,11)):
    for d in range(1,56//h+1):
        for t in range(57-h*d):
            z = mask(range(t,min(57,t+L*d),d))
            constraints[z] = min(h,constraints.get(z,13))

# Search the complete one- and two-exchange neighbourhood fixing index 0.
# With at most two new indices, each cap forbids either individual additions
# or adding a pair from one set. This avoids a SAT heuristic for the search.
orig = mask(S)
outside = ((1<<57)-1)^orig
pool = []
for k in (1,2):
    for rem in combinations(S[1:],k):
        base = orig ^ mask(rem)
        banned = 0
        pair_rules = []
        for z,h in constraints.items():
            room = h - (base&z).bit_count()
            if room<0:
                break
            if room==0:
                banned |= z
            elif room==1 and k==2 and (w:=z&outside).bit_count()>=2:
                pair_rules.append(w)
        else:
            allowed = outside & ~banned
            blocked = [0]*57
            for w in set(pair_rules):
                w &= allowed
                for j in bits(w):
                    blocked[j] |= w
            for ins in combinations(bits(allowed),k):
                if k==2 and blocked[ins[0]] & (1<<ins[1]):
                    continue
                M = tuple(bits(base|mask(ins)))
                H = tuple((J,P) for J in combinations(M,5) if (P:=short(J)) is not None)
                new = {P for _,P in H}-oldshort
                ss = sixes(M)
                pool.append(((len(new),len(ss),len(H),k),M,H,ss))
print("one/two-exchange masks passing initial guards:",len(pool),
      "by number of short shapes not witnessed on S:",
      sorted(Counter(e[0][0] for e in pool).items()),flush=True)
for score,M,H,ss in sorted(pool):
    proofs = [(J,six_cert(norm(J))) for J in ss]
    if any(None in W for _,W in proofs):
        continue
    assert all(four_cert(norm(J)) for J in combinations(M,4))
    sums = Counter(a+b for a,b in combinations(M,2))
    print("best certified neighbour; score (new short shapes,sextets,short copies,exchanges):",
          score,M)
    print("removed,added:",sorted(set(S)-set(M)),sorted(set(M)-set(S)))
    print("symmetric sextets and pairs of infinite-order witnesses (n,d,v):",proofs)
    print("pair-sum multiplicity histogram:",sorted(Counter(sums.values()).items()))
    print("all short quintets (indices,shape,already on S):",[(J,P,P in oldshort) for J,P in H])
    break
else:
    print("no fully certified neighbour; missing point witnesses are inconclusive")
```
