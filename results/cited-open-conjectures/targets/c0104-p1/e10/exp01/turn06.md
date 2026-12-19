```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb

# For two marks let U(k) be their terminal spectral multiplier. The
# unrestricted residue identity predicts sum_l U(k+e_l) = r U(k).
# Test the stronger suffix inequality at k=e_i, especially at q=i.
# Together with nonnegativity off the diagonal, the q=i inequality
# would pay both the crossing from 2e_i and the negative stay.
def two(J):
    r = len(J)
    D = comb(r, 2)
    pairs = [(i,l,J[l]-J[i]) for l in range(r) for i in range(l)]
    V, U = {}, {}
    def v(K):
        if K not in V:
            k = [0]*r
            for i in K:
                k[i] += 1
            a,b,c = 1,D,comb(D,2)
            for i,l,g in pairs:
                u = k[l]-k[i]
                t = g+u
                a,b,c = t*a,t*b-u*a,t*c-u*b
            V[K] = (a,c)
        return V[K]
    def u(K):
        if K not in U:
            a,c = v(K)
            U[K] = c-len(K)*a+sum(v(tuple(sorted((*K,i))))[0] for i in K)
        return U[K]
    diag = [u((i,)) for i in range(r)]
    pair = [[u(tuple(sorted((i,l)))) for l in range(r)] for i in range(r)]
    return diag,pair

def direct81(J):
    from math import factorial
    r=len(J); N=r-1+max(J); S=sum(J)+comb(r,2)
    X=1<<(2+(factorial(r)*(N+1)**S).bit_length())
    P=[[1,0,0,0,0]]
    for n in range(1,N+1):
        p=[X,0,0,0,0]
        for h in range(1,n):
            p=[(X+h)*p[d]+((n-h)*p[d-1] if d else 0) for d in range(5)]
        P.append(p)
    dp={0:[1,0,0,0,0]}
    for i in range(r):
        nxt={}
        for mask,p in dp.items():
            for l,j in enumerate(J):
                if mask>>l&1: continue
                q=P[i+j]
                sign=1-2*((mask>>(l+1)).bit_count()%2)
                dst=nxt.setdefault(mask|(1<<l),[0]*5)
                for d in range(5):
                    dst[d]+=sign*sum(p[e]*q[d-e] for e in range(d+1))
        dp=nxt
    v=dp[(1<<r)-1][4]; ans=[]
    for degree in range(S+1):
        c=(v+X//2)%X-X//2
        if c: ans.append((degree,S-degree-4,4,c))
        v=(v-c)//X
    assert v==0
    return ans

counts=Counter()
first={}
mins={}
def record(key,v,data):
    counts[key,(v>0)-(v<0)] += 1
    if v<0 and key not in first:
        first[key]=(data,v)

for r in range(2,17):
    cases=set()
    if r<=7:
        cases.update(combinations(range(1,r+6),r))
    for off in (2,):
        for d in (1,2,7):
            cases.add(tuple(off+i*d for i in range(r)))
        for place in range(1,r):
            for jump in (1,7,53):
                cases.add(tuple(off+i+jump*(i>=place) for i in range(r)))
        for parts in ((1,2,3),(1,3,7),(2,5,11),(1,2,9,10)):
            p=((0,)*r+parts)[-r:]
            cases.add(tuple(off+i+j for i,j in enumerate(p)))
        cases.add(tuple(off+i+i//3 for i in range(r)))
    for J in sorted(cases):
        a,b=two(J)
        for i in range(r):
            assert sum(b[i])==r*a[i],(J,i)
            v=0
            for q in reversed(range(r)):
                v+=b[i][q]
                excess=v-(r-q)*a[i]
                record("all suffixes",excess,(J,i,q))
                if q==i:
                    record("needed suffix",excess,(J,i,q))
                    record("weaker payment",3*v-a[i],(J,i,q))
                    if a[i] and q:
                        ratio=Fraction(v,a[i]*(r-q))
                        if r not in mins or ratio<mins[r][0]:
                            mins[r]=(ratio,J,i)
            for l in range(i+1,r):
                record("binary shifts",b[i][l],(J,i,l))
    print("r",r,"lists",len(cases),"min needed suffix/((r-i)U(e_i))",
          mins.get(r),"first obstructions",first,flush=True)
print("sign counts (+,0,-)",{key:tuple(counts[key,s] for s in (1,0,-1)) for key,_ in counts})
for J in sorted({data[0] for data,v in first.values()},key=lambda J:(len(J),J)):
    a=direct81(J)
    print("direct (8.1) for obstruction",J,"(x,a,b,coefficient)",a,flush=True)

# Uniform pointwise bound for every binary-shift U(k), |k|<=2.
# Write W_d=[z^d]Delta(J+k+zJ). Then
# U=W_2+W_1-(D+|k|)Delta(J+k)+sum_i k_i Delta(J+k+e_i).
# At strict endpoints, each ratio (j_l-j_i)/(n_l-n_i) is >=1
# except at upwards binary jumps; there are at most K(r-K) of
# those, and their ratios are >=1/2. All shifted deltas are >=0.
# At one tie, W1>0, W2/W1 >= (D-1)/2. Only incrementing the
# left tied site can give a negative delta. Its magnitude / W1
# is <= i+1 <= r-1 by telescoping the left reciprocal gaps.
# At two ties only W2 can survive, and it is nonnegative.
for r in range(4,11):
    D=comb(r,2)
    for K in (1,2):
        bad=K*(r-K)
        good=D-bad
        strict=(good+Fraction(bad,2)+comb(good,2)+Fraction(good*bad,2)
                +Fraction(comb(bad,2),4)-D-K)
        tied=1+Fraction(D-1,2)-(r-1)
        assert strict>=0 and tied>=0
        print("binary endpoint lower bounds r,K, strict/Delta, tied/W1",r,K,strict,tied)
```
