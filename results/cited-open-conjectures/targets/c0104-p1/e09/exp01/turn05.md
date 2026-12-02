```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import comb, factorial, prod

# In the normalized Wronskian, an unmarked step at time h, after k
# double steps, weighs x+h+k. A marked step either stays at k with
# weight -k or moves to k+1 with weight h+k. Group by remaining times
# j-h: a mark can then be moved to a larger column without losing eligibility.
def delta(E):
    return prod(v-u for u,v in combinations(E,2))

@cache
def weight(J,k,q):
    D=comb(len(J),2)
    a=[comb(D,i) for i in range(q+1)]
    for s,t in combinations(range(len(J)),2):
        v=J[t]-J[s]+k[t]-k[s]
        w=k[s]-k[t]
        a=[v*p+(w*a[i-1] if i else 0) for i,p in enumerate(a)]
    return a[q]

def run(J):
    r=len(J)
    D=comb(r,2)
    n=max(J)+r
    S=sum(J)+D
    # Uniform l1 bound: direct determinant at x=b=1, with absolute
    # permutation signs; and every marked subtotal with absolute signs.
    direct_bound=factorial(r)*(n+1)**S
    marked_bound=128*(1+S)**3*(n+5)**sum(J)*(2*(n+8))**D
    B=1 << (max(direct_bound,marked_bound).bit_length()+2)

    def digits(v):
        a=[]
        while v:
            c=v%B
            if 2*c>B: c-=B
            a.append(c)
            v=(v-c)//B
        return a

    @cache
    def column(j,T):
        a={0:1}
        for h in range(j):
            if j-h in T:
                z=defaultdict(int)
                for k,v in a.items():
                    if k: z[k]-=k*v
                    if h+k: z[k+1]+=(h+k)*v
                a=z
            else:
                a={k:(B+h+k)*v for k,v in a.items()}
        return tuple(a.items())

    @cache
    def P(n):
        a=[B if n else 1,0,0,0]
        for h in range(1,n):
            a=[(B+h)*v+((n-h)*a[k-1] if k else 0) for k,v in enumerate(a)]
        return a

    @cache
    def direct(C):
        if not C: return (1,0,0,0)
        i=len(C)-1
        a=[0]*4
        for t,j in enumerate(C):
            u,v=P(i+j),direct(C[:t]+C[t+1:])
            for k in range(4):
                a[k]+=(-1)**(t+i)*sum(u[d]*v[k-d] for d in range(k+1))
        return tuple(a)

    positions=[(i,t) for i,j in enumerate(J) for t in range(1,j)]
    groups=defaultdict(int)
    for L in range(4):
        for marks in combinations(positions,L):
            key=tuple(sorted(t for i,t in marks))
            lists=[[] for j in J]
            for i,t in marks: lists[i].append(t)
            for items in product(*(column(j,tuple(T)) for j,T in zip(J,lists))):
                k,w=zip(*items)
                v=weight(J,k,3-L)
                if L==1:
                    v+=delta(tuple(j+2*m for j,m in zip(J,k)))-delta(tuple(j+m for j,m in zip(J,k)))
                groups[key]+=v*prod(w)
    ref=direct(J)[3]
    assert sum(groups.values())==ref,J
    by=[sum(v for key,v in groups.items() if len(key)==L) for L in range(4)]
    return {key:digits(v) for key,v in groups.items()},[digits(v) for v in by],digits(ref)

tests=[J for r in range(1,6) for J in combinations(range(8),r)]
tests.extend([(0,1,3,6,7,9),(3,4,5,6,7,8),(2,3,5,8,9,10,12),
              (0,1,3,6,7,9,12,13),(2,3,4,5,6,7,8,9)])
counts,subtotals,first=Counter(),Counter(),{}
def sign(a):
    return "-" if any(v<0 for v in a) else "+" if a else "0"

for J in tests:
    G,by,full=run(J)
    if sign(full)=="-":
        k=next(i for i,v in enumerate(full) if v<0)
        print("DIRECT NEGATIVE",tuple(range(len(J))),J,k,sum(J)+comb(len(J),2)-k-3,3,full[k])
        break
    for L,p in enumerate(by):
        subtotals[L,sign(p)]+=1
    for key,p in G.items():
        L=len(key)
        counts[L,sign(p)]+=1
        if sign(p)=="-" and L not in first:
            k=next(i for i,v in enumerate(p) if v<0)
            first[L]=(J,key,k,p[k],full[k] if k<len(full) else 0)
    if J==(2,3,5,8,9,10,12):
        print("Previously negative virtual endpoint group; direct [x^46 a^21 b^3]:",full[46],
              "actual a degree",sum(J)+comb(len(J),2)-46-3)
    if J==(1,2,3):
        print("J=(1,2,3) remaining-time groups, x-coefficients in ascending order:",
              [(key,p) for key,p in sorted(G.items()) if p])
print("Checked minors:",len(tests))
print("Remaining-time group signs:",sorted(counts.items()))
print("Subtotal signs after summing remaining-time lists:",sorted(subtotals.items()))
print("First negative remaining-time group per event count (J,times,k,group[x^k],direct[x^k b^3]):",
      sorted(first.items()))
```
