```python
from math import comb
from fractions import Fraction
from collections import defaultdict

# Arity-free restriction closure. Encode an indicator's diagonal by the
# integer vector c such that h(z/(1+z)) = sum c[k] z^k / (1+z)^d.
# Splitting a Boolean input gives parent numerator (A+zB)/(1+z).
# Divisibility is exactly A(-1)=B(-1). We forget equality of individual
# top Walsh coefficients, so a closed SAFE set proves a bound, whereas
# an unsafe state is only a relaxed witness.
def closure(d):
    unit = tuple(comb(d,k) for k in range(d+1))
    zero = (0,)*(d+1)
    cols = [[sum(comb(k,i)*comb(d-k,j-i)*3**(d-k-j+2*i)
                 for i in range(max(0,j-d+k),min(k,j)+1))
             for k in range(d+1)] for j in range(d+1)]
    def score(c,j):
        return sum(x*y for x,y in zip(c,cols[j]))
    def top(c):
        return sum(c[::2])-sum(c[1::2])
    def glue(A,B):
        out=[A[0]]
        for k in range(1,d+1):
            out.append(A[k]+B[k-1]-out[-1])
        assert out[-1]==B[-1]
        return tuple(out)
    states={zero,unit}
    frontier=set(states)
    n=0
    while True:
        groups=defaultdict(list)
        for c in states:
            groups[top(c)].append(c)
        work=sum(len(groups[top(c)]) for c in frontier)
        if work>2000000:
            print("d",d,"budget cutoff at arity",n,"states",len(states),
                  "frontier comparisons",work)
            return
        new=set()
        for A in frontier:
            for B in groups[top(A)]:
                if A!=B:
                    new.add(glue(A,B))
                    new.add(glue(B,A))
        new-=states
        if not new:
            print("d",d,"fixed point at arity",n,"size",len(states),
                  "ALL arities safe at a=1/2, m=d")
            return
        n+=1
        worst=min((Fraction(score(c,j),4**d*comb(d,j)),c,j)
                  for c in new for j in range(d+1))
        if worst[0]<0:
            print("d",d,"first relaxed failure arity",n,
                  "states at that arity",len(states)+len(new),
                  "min indicator b, reduced numerator, j:",worst)
            return
        states.update(new)
        frontier=new

for d in range(1,7):
    closure(d)
```
