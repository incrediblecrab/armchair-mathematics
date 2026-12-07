```python
from itertools import combinations, product
from functools import lru_cache
from math import comb, prod
from collections import Counter

def mask(S): return sum(1 << x for x in S)
def sub(A,B): return A & B == A
def add(x,y): return (x%5+y%5)%5 + 5*((x//5+y//5)%5)
def mul(x,y):
    a,b,c,d=x%5,x//5,y%5,y//5
    return (a*c+2*b*d)%5 + 5*((a*d+b*c)%5)

T=mask((0,1,2,3,4,25)); E=(1<<26)-1
gens=[[add(x,t) for x in range(25)]+[25] for t in (1,5)]
gens += [[mul(x,t) for x in range(25)]+[25] for t in range(1,25)]
gens += [[25]+[next(y for y in range(1,25) if mul(x,y)==1) for x in range(1,25)]+[0]]
planes={T}; todo=[T]
while todo:
    H=todo.pop()
    for g in gens:
        G=mask(g[x] for x in range(26) if H>>x & 1)
        if G not in planes: planes.add(G); todo.append(G)
lines=[mask(p) for p in combinations(range(26),2)]
def matching(L):
    return frozenset(H&T for H in planes if sub(L,H) and (H&T).bit_count()==2)
Xs=[L for L in lines if not L&T and matching(L)==matching(mask((6,21)))]
I=mask((0,25))
assert len(Xs)==7 and all(I not in matching(X) for X in Xs)
flats=[0]+[1<<x for x in range(26)]+lines+sorted(planes)+[E]
mid={(P,B):tuple(G for G in flats if G!=P and G!=B and sub(P,G) and sub(G,B))
     for P in flats for B in flats if P!=B and sub(P,B)}
def rank(A):
    if A.bit_count()<=2: return A.bit_count()
    return 3 if any(sub(A,H) for H in planes) else 4

# Boundary control: z(F)=(h-1)[I<=F]+2[X<=F]+[T<=F], including F=E.
# Check every strict interval, then multiply three times using Definition 1.1:
# only comparable extensions survive, with degree one for each complete flag.
def chow(h,X):
    supports=((I,h-1),(X,2),(T,1))
    z={F:sum(w for A,w in supports if sub(A,F)) for F in flats}
    ext={}
    for (P,B),gs in mid.items():
        masses=[]
        for A,w in supports:
            if sub(A,B) and not sub(A,P):
                s=A & ~P
                masses.append((s & -s,w))
        assert sum(w for _,w in masses)==z[B]-z[P]
        terms=[]
        for G in gs:
            c=sum(w for p,w in masses if p&G)-(z[G]-z[P])
            assert c>=0
            if c: terms.append((G,c))
        ext[P,B]=terms
    @lru_cache(None)
    def degree(flag):
        if len(flag)==5: return 1
        return sum(c*degree(flag[:j+1]+(G,)+flag[j+1:])
                   for j,(P,B) in enumerate(zip(flag,flag[1:]))
                   for G,c in ext[P,B])
    return degree((0,E))

# Independent LLPP simplicial-bundle computation. For exponents -w_j,
# each admissible multi-index m contributes product (-1)^m_j binom(w_j,m_j).
def llpp(h,X):
    A=(I,X,T); w=(h-1,2,1)
    ranks={}
    for k in range(1,4):
        for J in combinations(range(3),k):
            U=0
            for j in J: U|=A[j]
            ranks[J]=rank(U)
    chi=0
    for m in product(range(4),repeat=3):
        if sum(m)>3: continue
        if any(sum(m[j] for j in J)>=r for J,r in ranks.items()): continue
        chi+=(-1)**sum(m)*prod(comb(b,n) for b,n in zip(w,m))
    return -chi

print("boundary controls: strict intervals per divisor",len(mid))
for h in range(3,9):
    results=Counter((chow(h,X),llpp(h,X)) for X in Xs)
    assert results=={(6*(2*h-1),0):7}
    print("h",h,"(flag Chow volume, independent LLPP Q): multiplicity",dict(results))
```
