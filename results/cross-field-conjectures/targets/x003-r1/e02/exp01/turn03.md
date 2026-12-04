```python
from itertools import product, combinations, permutations
from functools import lru_cache
from math import gcd
from fractions import Fraction as F

L = tuple(m for m in product(range(-2,3), repeat=3) if m > (0,0,0) and gcd(*m)==1)
assert len(L)==49
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def neg(x): return tuple(-a for a in x)
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def cross(x,y): return tuple(x[(i+1)%3]*y[(i+2)%3]-x[(i+2)%3]*y[(i+1)%3] for i in range(3))
def cof(A): return tuple(cross(A[(i+1)%3],A[(i+2)%3]) for i in range(3))
def mv(A,m): return tuple(dot(r,m) for r in A)
def one(x): return sum(map(abs,x))
def det(A): return dot(A[0],cof(A)[0])

centers=[
    ("65",((-4,4,-2),(-4,-6,-7),(-4,-2,3)),12),
    ("56",((15,-5,10),(-3,-15,-6),(12,-10,-16)),30)
]

def point_groups(A):
    H=(A,cof(A))
    def orth(s,g):
        return all(min(v)>=0 or max(v)<=0 for v in zip(*(mv(H[s],m) for m in g)))
    def incident(ms,n):
        return [m if dot(m,n)==1 else neg(m) for m in ms if abs(dot(m,n))==1]
    labs=[sorted(L,key=lambda m:(one(mv(h,m)),m))[:18] for h in H]
    candidates=[]
    for s in (0,1):
        for n in labs[1-s]:
            for tri in combinations(incident(labs[s],n),3):
                d=det(tri)
                if not d or not orth(s,tri): continue
                rows=cof(tri) if d>0 else tuple(map(neg,cof(tri)))
                G=(tri,(n,)) if s==0 else ((n,),tri)
                candidates.append((G,tuple((1-s,r,n) for r in rows)))
    for a,b0 in combinations(labs[0],2):
        for b in (b0,neg(b0)):
            if not orth(0,(a,b)): continue
            ns=[n for n in incident(labs[1],a) if dot(n,b)==1]
            for c,d in combinations(ns,2):
                if orth(1,(c,d)):
                    candidates.append((((a,b),(c,d)),((0,a,sub(a,b)),(0,b,sub(b,a)),
                                                       (1,c,sub(c,d)),(1,d,sub(d,c)))))
    return [(g,t) for g,t in candidates if all(dot(mv(H[s],a),mv(H[s],b))>=0 for s,a,b in t)]

def disjunction_covers(terms):
    if any(not t for t in terms): return True
    if not terms: return False
    atom=next(iter(min(terms,key=len)))[0]
    for sign in (-1,1):
        reduced=[t-{(atom,sign)} for t in terms if (atom,-sign) not in t]
        if not disjunction_covers(reduced): return False
    return True

def interval_cover(A,r,groups):
    C=cof(A)
    def err(i,j):
        k,l=(i+1)%3,(i+2)%3
        a,b=(j+1)%3,(j+2)%3
        return r*(abs(A[k][a])+abs(A[l][b])+abs(A[k][b])+abs(A[l][a])+2*r)
    E=tuple(tuple(err(i,j) for j in range(3)) for i in range(3))
    @lru_cache(None)
    def bounds(s,m):
        x=mv((A,C)[s],m)
        e=(r*one(m),)*3 if not s else mv(E,tuple(map(abs,m)))
        return tuple((v-t,v+t) for v,t in zip(x,e))
    def nonnegative(s,a,b):
        return sum(min(x*y for x in u for y in v) for u,v in zip(bounds(s,a),bounds(s,b)))>=0
    # A term is a sufficient assignment of signs of individual vector entries.
    # An occurrence of -m must use the opposite sign of the occurrence of m.
    # Test the union, rather than asking either certificate to cover both signs.
    def terms_for(G):
        terms={frozenset()}
        for s,g in enumerate(G):
            if len(g)==1: continue
            for i in range(3):
                opts=[]
                for sign in (1,-1):
                    lits=set()
                    for m in g:
                        lo,hi=bounds(s,m)[i]
                        if sign==-1: lo,hi=-hi,-lo
                        if hi<0: break
                        if lo<0:
                            a=max(m,neg(m))
                            lits.add(((s,a,i),sign if m==a else -sign))
                    else: opts.append(frozenset(lits))
                terms={t|o for t in terms for o in opts
                       if not any((v,-sg) in t for v,sg in o)}
        return terms
    pieces=[(G,t) for G,tests in groups if all(nonnegative(*v) for v in tests)
            for t in terms_for(G)]
    return disjunction_covers([t for G,t in pieces]),pieces

for name,H,s in centers:
    groups=point_groups(H)
    S=s*2**16
    A=tuple(tuple(v*2**16 for v in row) for row in H)
    lo,hi=0,2**13
    assert interval_cover(A,0,groups)[0]
    assert not interval_cover(A,s*hi,groups)[0]
    while lo+1<hi:
        mid=(lo+hi)//2
        if interval_cover(A,s*mid,groups)[0]: lo=mid
        else: hi=mid
    ok,pieces=interval_cover(A,s*lo,groups)
    assert ok
    print(name,"point groups",len(groups),"full 9D closed cube certified at entry radius",
          F(lo,2**16),"first unsuccessful grid radius",F(hi,2**16))
    for G,t in pieces:
        print("  primal/dual groups",G,"sufficient signs (side 0=B or 1=cof(B), label, row 0-based):",sorted(t))

# Check whether the two exceptional normalized bases actually represent
# the same equality case under duality, axis symmetries, and rebasing:
# B56 = P*(B65^-T/3)*U, U integral unimodular.
_,A,s=centers[0]
_,H,h=centers[1]
for perm in permutations(range(3)):
    for signs in product((-1,1),repeat=3):
        # U = 3*B65^T*P^T*B56, with (P^T H)[i,:]=signs[i]*H[perm[i],:].
        U=tuple(tuple(F(3*sum(A[k][i]*signs[k]*H[perm[k]][j] for k in range(3)),s*h)
                      for j in range(3)) for i in range(3))
        if all(x.denominator==1 for row in U for x in row) and abs(det(U))==1:
            print("dual equivalence: P^T row permutation",perm,"row signs",signs,
                  "U",tuple(tuple(map(int,row)) for row in U))
            break
    else: continue
    break
else:
    print("not equivalent by normalized duality and signed coordinate permutations")
```
