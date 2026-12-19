```python
from functools import lru_cache
from itertools import combinations
from math import comb
from time import monotonic

# q=a/2, t=4q+1, x=m-a, u=x/(x+t). The ratio B_(a+j)/B_a
# is the product over 0<=i<j of (u*t-(1-u)*i)/(t+(1-u)*i).
# Each factor is increasing in both u and t and is <=u. Thus A=0
# requires u>1/2: otherwise the two negative terms sum to <=1/2+1/8.
# After division by t*B_a, T-a^2*A has weights j*(1+(j-1)/t).
# Enclose both sums over continuous u and an UNBOUNDED tail of q.
W = 96
S = 1 << 56
thresholds = (1, 16, 256, 4096, 65536, 1_000_001, 16_000_001, 1 << 30)
start = monotonic()

@lru_cache(maxsize=4096)
def boxes(qmin, k, v):
    # u in [v/2^k,(v+1)/2^k]. All stored endpoints are
    # integers representing rigorous bounds in units of 1/S.
    D = 1 << k
    t = 4*qmin+1
    L, U, JL, JU = [S], [S], [0], [0]
    for i in range(W):
        n = max(0, v*t-(D-v)*i)
        den = D*t+(D-v)*i
        l = L[-1]*n//den
        h = (U[-1]*(v+1)+D-1)//D
        j = i+1
        L.append(l)
        U.append(h)
        JL.append(j*l)
        JU.append((j*(t+j-1)*h+t-1)//t)
    return L,U,JL,JU

def excludes_tail(J, qmin, depth):
    b,c,d,w = J
    todo = [(1,1)]
    while todo:
        k,v = todo.pop()
        L,U,JL,JU = boxes(qmin,k,v)
        if (S+L[d]+L[w] > U[b]+U[c] or S+U[d]+U[w] < L[b]+L[c]
            or JL[d]+JL[w] > JU[b]+JU[c] or JU[d]+JU[w] < JL[b]+JL[c]):
            continue
        if k == depth:
            return False
        todo.extend(((k+1,2*v),(k+1,2*v+1)))
    return True

def run():
    cumulative = 0
    unresolved = []
    for w in range(6,W+1,2):
        counts = [0]*(len(thresholds)+1)
        hardest = (-1,None)
        for b,c in combinations(range(1,w,2),2):
            for d in range(c+1,w,2):
                if monotonic()-start > 268:
                    print("STOP before gaps", (0,b,c,d,w), "partial histogram", counts,
                          "total completed",cumulative+sum(counts),
                          "unresolved examples",unresolved[:12],flush=True)
                    return
                J = (b,c,d,w)
                for h,q in enumerate(thresholds):
                    # Falling back to a later threshold or declaring a pattern
                    # unresolved is conservative; no approximate exclusions.
                    if excludes_tail(J,q,(12,12,13,14,16,18,21,24)[h]):
                        break
                else:
                    h = len(thresholds)
                    unresolved.append(J)
                counts[h] += 1
                if h > hardest[0]:
                    hardest = (h,J)
        assert sum(counts) == comb(w//2,3)
        cumulative += sum(counts)
        print("span",w,"tail-minimum-q histogram",counts,
              "hardest example",hardest[1],"cumulative patterns",cumulative,
              "seconds",round(monotonic()-start,1),flush=True)
    print("unresolved:",len(unresolved),unresolved[:12])

print("histogram columns (first sufficient q lower bound, then unresolved):",
      thresholds,flush=True)
run()
```
