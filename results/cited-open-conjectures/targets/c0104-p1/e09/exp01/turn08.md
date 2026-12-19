```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, prod

def delta(n):
    return prod(v-u for u,v in combinations(n,2))

def step(n,i):
    a=list(n)
    a[i]+=1
    return tuple(a)

def scalar_tests(J):
    r=len(J)
    D=comb(r,2)
    zero=(0,)*r
    E=[step(zero,i) for i in range(r)]

    @cache
    def V(k):
        n=tuple(j+t for j,t in zip(J,k))
        a=[1,0,0]
        for i,j in combinations(range(r),2):
            c=n[j]-n[i]
            w=k[i]-k[j]
            a=[c*a[0],c*a[1]+w*a[0],c*a[2]+w*a[1]]
        return tuple(a)

    def W(k):
        v,d,_=V(k)
        return D*v+d

    # L=1: individual marked columns; L=2, h<g: fix the column l
    # bearing the smaller mark h, then sum over the larger mark g.
    one=[]
    two=[]
    for i,k in enumerate(E):
        v,d,e=V(k)
        u=V(step(k,i))[0]
        one.append(comb(D,2)*v+D*d+e+u-v)
    for h,g in combinations(range(1,J[-1]),2):
        for l,j in enumerate(J):
            w=j-h
            if w<=0: continue
            p=sum((a-g)* (w+int(i==l))*W(step(E[l],i))
                  for i,a in enumerate(J) if a>g)
            p-=max(j-g,0)*W(E[l])
            two.append(((h,g,l),p))
    for i,j in combinations(range(r),2):
        assert W(step(E[i],j))>=0, ("two equal thresholds",J,i,j)

    # L=3 with the two smaller thresholds equal: fix their two distinct
    # columns B first. The remaining scalar is tested before summing B.
    eq=[]
    for h,g in combinations(range(1,J[-1]),2):
        for i,l in combinations((i for i,j in enumerate(J) if j>h),2):
            w={i:J[i]-h,l:J[l]-h}
            base=w[i]*w[l]
            k=step(E[i],l)
            u=sum(max(j-g,0)*(base+(base//w[t] if t in w else 0))
                  *V(step(k,t))[0] for t,j in enumerate(J))
            d=sum(max(J[t]-g,0)*(base//w[t]) for t in w)*V(k)[0]
            eq.append(u-d)
    return one,two,eq

# For three distinct thresholds an intermediate Vandermonde may vanish.
# The NEXT single-mark operator is symmetric in the endpoints:
# A_h f(n) = sum_i (n_i-h)_+ f(n+e_i); the stationary part is -|k| f.
# Consequently colliding intermediate states contribute zero after symmetrization.
# On strict states, test monotonicity of F_h=A_h Delta / Delta. This is
# sufficient for the two remaining marks, via
# A_g(Delta*(F_h-2))/Delta -(F_h-1) >= (F_g-1)*(F_h-2)-1.
@cache
def Fnum(n,h):
    return sum((j-h)*delta(step(n,i)) for i,j in enumerate(n) if j>h)

stats=Counter()
first={}
for r in range(1,8):
    tests=list(combinations(range(9),r))
    if r>=3:
        tests += [tuple(2*i+1 for i in range(r)),
                  tuple(i+i//3+2 for i in range(r))]
    for J in tests:
        a,b,c=scalar_tests(J)
        for tag,items in (("one",list(enumerate(a))),("two",b),
                          ("three equal-low",list(enumerate(c)))):
            for key,v in items:
                stats[tag,"negative" if v<0 else "positive" if v else "zero"]+=1
                if v<0 and (tag,r) not in first:
                    first[tag,r]=(J,key,v)
        d=delta(J)
        for h in range(1,J[-1]):
            u=Fnum(J,h)
            assert u>=max(J[-1]-h,0)*d
            for i in range(r):
                n=step(J,i)
                v=delta(n)
                if v:
                    assert Fnum(n,h)*d>=u*v,(J,n,h)
                    stats["F monotonicity","verified"]+=1
print("Exact scalar tests:",sorted(stats.items()))
print("First signed refinements by rank:",sorted(first.items()))

# Print the summands in the potentially hardest remaining L=2 case:
# collision, overtake, or an adjacent third particle blocking the overtake.
for J in ((1,2,3),(3,4,5,6),(2,3,5,8,9,10,12)):
    _,b,_=scalar_tests(J)
    print("J, L=2 scalars at h=1,g=2 for each eligible low-mark column:",
          J,[(J[l],v) for (h,g,l),v in b if (h,g)==(1,2)])
```
