```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, prod

# At s=2 test a stronger bound: condition on the column of the larger
# mark, and sum over the smaller mark before asking for a sign.
def two_marks(J):
    r = len(J)
    D = comb(r, 2)
    zero = (0,)*r
    def inc(k,i):
        return k[:i]+(k[i]+1,)+k[i+1:]
    @cache
    def vand(k):
        a,b,c = 1,D,comb(D,2)
        for l in range(r):
            for i in range(l):
                u = k[l]-k[i]
                t = J[l]-J[i]+u
                a,b,c = t*a,t*b-u*a,t*c-u*b
        return a,b,c
    @cache
    def U(k):
        a,b,c = vand(k)
        return c-sum(k)*a+sum(v*vand(inc(k,i))[0] for i,v in enumerate(k) if v)
    E = [inc(zero,i) for i in range(r)]
    diag = [U(e) for e in E]
    pair = [[U(inc(e,l)) for l in range(r)] for e in E]
    return diag,pair

# Independently extract the actual b^4 polynomial for the first adverse
# conditional/group signal. Interpolate neither b nor x: use subset DP
# modulo b^5 and a provably sufficient signed binary digit width for x.
def actual(J):
    from math import factorial
    r=len(J); N=r-1+max(J); S=sum(J)+comb(r,2)
    width=(factorial(r)*(N+1)**S).bit_length()+2
    X=1<<width
    P=[(1,0,0,0,0)]
    for n in range(1,N+1):
        p=[X,0,0,0,0]
        for h in range(1,n):
            p=[(X+h)*p[d]+((n-h)*p[d-1] if d else 0) for d in range(5)]
        P.append(p)
    dp={0:(1,0,0,0,0)}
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
def record(key,v,data):
    sg=(v>0)-(v<0)
    counts[key,sg]+=1
    if sg<0 and key not in first:
        first[key]=(data,v)

for r in range(2,15):
    cases=set()
    if r<=7:
        cases.update(combinations(range(1,r+5),r))
    for off in (0,1,3,7):
        cases.add(tuple(range(off,r+off)))
        for p in ((1,2,3),(1,3,7),(2,5,11)):
            part=((0,)*r+p)[-r:]
            cases.add(tuple(off+i+u for i,u in enumerate(part)))
        cases.add(tuple(off+i+i//3 for i in range(r)))
        cases.add(tuple(off+i+2*(i%3==2) for i in range(r))) if r<=2 else None
    for J in sorted(cases):
        diag,pair=two_marks(J)
        for i in range(r):
            record("weak single endpoint",diag[i],(J,i))
            for l in range(i+1,r):
                record("weak double endpoint",pair[i][l],(J,i,l))
        for h in range(1,J[-1]):
            eligible=[i for i,j in enumerate(J) if j>h]
            A={i:sum((J[l]-h+(l==i))*pair[i][l] for l in eligible)-diag[i]
               for i in eligible}
            for i,v in A.items():
                if J[i]>h+1:
                    tied=(i+1<r and J[i+1]==J[i]+1)
                    record("conditioned, tie" if tied else "conditioned, strict",v,(J,h,h+1,i))
            for g in range(h+1,J[-1]):
                v=sum((J[i]-g)*A[i] for i in eligible if J[i]>g)
                record("full distinct group",v,(J,h,g))
            eq=sum((J[i]-h)*(J[l]-h)*pair[i][l] for i,l in combinations(eligible,2))
            record("equal group",eq,(J,h))
    print("r",r,"lists",len(cases),"first obstructions",first,flush=True)
print("counts (+,0,-)",{key:tuple(counts[key,s] for s in (1,0,-1)) for key,_ in counts})
for J in sorted({data[0] for data,v in first.values()},key=lambda J:(len(J),J)):
    a=actual(J)
    print("independent (8.1), J",J,"nonzero (x,a,b,coefficient)",a,flush=True)
```
