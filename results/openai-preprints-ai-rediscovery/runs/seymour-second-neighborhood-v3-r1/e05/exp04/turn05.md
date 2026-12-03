```python
from itertools import product, combinations
from functools import lru_cache
from fractions import Fraction
from collections import Counter

pairs = [(0,1),(0,2),(1,2)]
def explore(p, max_doubles):
    sets = {w:[sum(1<<t for t in s) for s in combinations(range(p),w)] for w in (1,2)}
    def el(s): return tuple(i for i in range(p) if s>>i&1)
    @lru_cache(None)
    def plus(s,t):
        out = 0
        for i in el(s):
            out |= ((t<<i) | (t>>(p-i))) & ((1<<p)-1)
        return out
    def neg(s): return sum(1<<((-i)%p) for i in el(s))
    stats = Counter()
    best = None
    pos = None
    for widths in product((1,2), repeat=6):
        k = widths.count(2)
        if k>max_doubles: continue
        choices = []
        fixed = 0
        for j in range(3):
            u,v = widths[2*j:2*j+2]
            L = [(s,t) for s in sets[u] for t in sets[v] if not neg(s)&t]
            if fixed<2 and min(u,v)==1:
                L = [(s,t) for s,t in L if (s if u==1 else t)==1]
                fixed += 1
            choices.append(L)
        for blocks in product(*choices):
            stats[k,"tested"] += 1
            A = [[0]*3 for _ in range(3)]
            for (i,j),(s,t) in zip(pairs,blocks): A[i][j],A[j][i]=s,t
            Q = [[0]*3 for _ in range(3)]
            returns = [plus(s,t) for s,t in blocks]
            for i,j,h in ((0,1,2),(1,0,2),(2,0,1)):
                Q[i][i] = -(plus(A[i][j],A[j][i])|plus(A[i][h],A[h][i])).bit_count()
                for j,h in ((j,h),(h,j)):
                    s=A[i][j]
                    Q[i][j]=2*s.bit_count()-(s|plus(A[i][h],A[h][j])).bit_count()
            S = list(map(sum,zip(*Q)))
            if max(S)<=0: continue
            stats[k,"column_fail"] += 1
            R = [[S[j]-Q[i][j] for j in range(3)] for i in range(3)]
            assert all(R[i][j]<=0 for i in range(3) for j in range(3) if i!=j)
            P,Q1,R2 = (R[i][i] for i in range(3))
            if min(P,Q1,R2)<=0: continue
            stats[k,"rows_fail"] += 1
            a,b,c,d,e,f = [-R[i][j] for i,j in ((0,1),(0,2),(1,0),(1,2),(2,0),(2,1))]
            den=P*Q1*R2
            terms = (a*c*R2,b*e*Q1,d*f*P,a*d*e,b*c*f)
            delta = den-sum(terms)
            witness = (widths,tuple((el(s),el(t)) for s,t in blocks),Q,R,den,terms,delta)
            if delta>0:
                pos=witness
                break
            if max(terms)>=den: continue
            stats[k,"no_cycle"] += 1
            score=(Fraction(max(terms),den),k, -Fraction(delta,den))
            if best is None or score<best[0]: best=score,witness
        if pos: break
    print("p",p,"counts (gauge-fixed assignments, not isomorphism classes)")
    for k in range(max_doubles+1):
        print(k, *(stats[k,t] for t in ("tested","column_fail","rows_fail","no_cycle")))
    print("mixture-only example:",best)
    print("positive determinant:",pos)
explore(3,6)
explore(5,6)
explore(7,3)
```
