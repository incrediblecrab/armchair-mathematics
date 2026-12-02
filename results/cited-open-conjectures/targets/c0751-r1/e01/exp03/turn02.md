```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from functools import reduce, lru_cache
from math import gcd

S14=[(-5,-5),(5,-5),(-1,-2),(1,-2),(-2,-1),(-1,-1),(2,-1),
     (-2,1),(-1,1),(2,1),(-1,2),(1,2),(-5,5),(5,5)]
S16=S14+[(-3,-3),(3,3)]
S18=S16+[(-3,3),(3,-3)]
A1=([(3*i-1,-1) for i in range(-1,3)]
    +[(2*i-1,0) for i in range(-5,7) if i!=1]
    +[(3*i+1,1) for i in range(-2,2)]+[(-1,2)])

# One common-step consecutive band at every site, with arbitrary positive
# lengths n_i and arbitrary starts. Test all lengths, with no height cutoff.
# For a footprint direction with exactly two pairs (i,j,g) and (k,l,h),
# no three sites are collinear in that direction. Every lifted slope must
# occur an even number of times, or a generic normal perpendicular to it
# gives odd m (assuming even total size). Thus the two slope generating
# polynomials coincide over F_2. After aligning their smallest exponents:
# I_i(X^h) I_j(X^h) = I_k(X^g) I_l(X^g), I_i=1+...+X^(n_i-1).
# Clearing denominators equates products of three binomials 1+X^e
# with exponent triples (h*n_i,h*n_j,2*g) and (g*n_k,g*n_l,2*h).
# Duplicate exponents merge a,a -> 2a; reduced lists are unique by
# cancelling the smallest exponent. For triples the possibilities are
# a direct permutation, or a duplicate on both sides with crossed matches
# after merging. If both triples reduce to one entry they were permutations.

def norm(row):
    d=reduce(gcd,row,0)
    if not d: return tuple(row)
    if next(x for x in row if x)<0: d=-d
    return tuple(x//d for x in row)

def scale(s,row): return tuple(s*x for x in row)
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def plus(a,b): return tuple(x+y for x,y in zip(a,b))
def pivot(r): return next(i for i,v in enumerate(r) if v)

@lru_cache(maxsize=90000)
def add(B,r):
    r=norm(r)
    for t in B:
        p=pivot(t)
        if r[p]:
            r=norm(tuple(t[p]*x-r[p]*y for x,y in zip(r,t)))
    if not any(r): return B
    p=pivot(r)
    if p==len(r)-1: return None
    C=[norm(tuple(r[p]*x-t[p]*y for x,y in zip(t,r))) if t[p] else t for t in B]
    C.append(r)
    C.sort(key=pivot)
    for t in C:
        # Exact necessary checks for positive integral n_i.
        if t[-1]%reduce(gcd,t[:-1],0): return None
        if sum(v!=0 for v in t[:-1])==1 and -t[-1]<t[pivot(t)]: return None
        if min(t[:-1])>=0 and sum(t[:-1])+t[-1]>0: return None
    return tuple(C)

def extend(B,eqs):
    for r in eqs:
        B=add(B,r)
        if B is None: break
    return B

def double_blocks(P):
    D=defaultdict(list)
    for i,j in combinations(range(len(P)),2):
        a,b=P[j][0]-P[i][0],P[j][1]-P[i][1]
        if (a,b)<(0,0): i,j,a,b=j,i,-a,-b
        g=gcd(a,b)
        D[a//g,b//g].append((i,j,g))
    return [(v,*t) for v,t in sorted(D.items()) if len(t)==2]

def branches(E,C,t):
    v,(i,j,g),(k,l,h)=t
    if g==h:
        return [(sub(E[i],E[a]),sub(E[j],E[b])) for a,b in ((k,l),(l,k))]
    d=gcd(g,h); g//=d; h//=d
    L=(scale(h,E[i]),scale(h,E[j]),scale(2*g,C))
    R=(scale(g,E[k]),scale(g,E[l]),scale(2*h,C))
    ans=[tuple(sub(a,b) for a,b in zip(L,Q)) for Q in permutations(R)]
    for a,b,c in ((0,1,2),(0,2,1),(1,2,0)):
        for f,s,t in ((0,1,2),(0,2,1),(1,2,0)):
            ans.append((sub(L[a],L[b]),sub(R[f],R[s]),
                        sub(scale(2,L[a]),R[t]),sub(L[c],scale(2,R[f]))))
    return ans

def forms(B,N):
    rows={pivot(r):r for r in B}
    free=[j for j in range(N) if j not in rows]
    def form(i):
        if i not in rows: return "n"+str(i)
        r=rows[i]
        terms=[str(-r[-1])] if r[-1] else []
        terms+=["%+d*n%d"%(-r[j],j) for j in free if r[j]]
        return "(" + "".join(terms) + ")/" +str(r[i])
    return free,[form(i) for i in range(N)]

def solve(label,P):
    N=len(P)
    eye=[tuple(int(i==j) for j in range(N+1)) for i in range(N+1)]
    E,C=eye[:-1],eye[-1]
    T=double_blocks(P)
    B=()
    for v,(i,j,g),(k,l,h) in T:
        # Equality of degrees.
        B=add(B,plus(sub(scale(h,plus(E[i],E[j])),scale(g,plus(E[k],E[l]))),
                     scale(2*(g-h),C)))
    T.sort(key=lambda t:(t[1][2]==t[2][2],t[0]))
    print("\n",label,"unequal spans",
          [(v,(i,j,g),(k,l,h)) for v,(i,j,g),(k,l,h) in T if g!=h],flush=True)
    states={B}
    counts=[]
    for s,t in enumerate(T):
        opts=branches(E,C,t)
        out={q for b in states for rules in opts if (q:=extend(b,rules)) is not None}
        states=out
        counts.append(len(states))
        if not states or len(states)>1500: break
    print("blocks processed",len(counts),"/",len(T),"exact branch counts",counts)
    print("necessary affine spaces by dimension",dict(Counter(N-len(b) for b in states)))
    if states:
        fixed_sets=[set() for i in P]
        for b in states:
            rows={pivot(r):r for r in b}
            for i in range(N):
                r=rows.get(i)
                fixed_sets[i].add(-r[-1]//r[i] if r and sum(bool(x) for x in r[:-1])==1 else None)
        print("globally finite length domains",
              {i:sorted(vals) for i,vals in enumerate(fixed_sets) if None not in vals})
        for b in sorted(states,key=lambda b:(len(b),b))[:3]:
            print("free site indices; length forms",forms(b,N))
    add.cache_clear()

for name,P in (("S14",S14),("S16",S16),("S18",S18),("A1",A1)):
    solve(name,P)
```
