```python
from bisect import bisect_left
from collections import Counter
from math import comb, gcd
from time import monotonic

n = 8276
K = [k for k in range(1679, 3299) if k != 2069]
assert len(K) == 1619
Z = (set(range(1679)) | set(range(3299, 4978)) | set(range(6598, n+1))
     | {2069, 6207})
assert set(range(n+1)) - Z == set(K) | {n-k for k in K}

C = [1]
for k in range(1, K[-1]+1):
    C.append(C[-1]*(n-k+1)//k)
assert C[K[-1]] == comb(n, K[-1])
X = [n-2*k for k in K]
slope = [x*x for x in X]
assert all(a > b for a,b in zip(slope,slope[1:]))

def exhaust(odd, seconds):
    # Odd tests: d_k=(-1)^k(F(k)-F(n-k)) ranges over {-1,0,1}.
    # Even tests when D=0: d_k=(-1)^k F(k); omit the common factor 2.
    w = [C[k]*(x if odd else 1) for k,x in zip(K,X)]
    v = [a*b for a,b in zip(w,slope)]
    digits = [(-1,0,1) if odd else ((-1,0) if k%2 else (0,1)) for k in K]

    loA,loB,capA,capB = [0],[0],[0],[0]
    ga,gb,gc = [0],[0],[0]
    pivot = slope[0]
    for a,b,ds in zip(w,v,digits):
        lo,hi = ds[0],ds[-1]
        loA.append(loA[-1]+lo*a)
        loB.append(loB[-1]+lo*b)
        capA.append(capA[-1]+(hi-lo)*a)
        capB.append(capB[-1]+(hi-lo)*b)
        ga.append(gcd(ga[-1],a))
        gb.append(gcd(gb[-1],b))
        gc.append(gcd(gc[-1],b-pivot*a))

    # After subtracting the lower bounds, fill a prescribed first moment
    # using the largest slopes first. This gives the exact maximum second
    # moment over the continuous relaxation. Complementing gives the minimum.
    def upper(y,s):
        if not y:
            return 0
        j = bisect_left(capA,y,1,s+1)-1
        return capB[j] + (y-capA[j])*slope[j]

    def feasible(s,A,B):
        if not s:
            return A == B == 0
        y,z = A-loA[s],B-loB[s]
        if not (0 <= y <= capA[s] and 0 <= z <= capB[s]):
            return False
        if z > upper(y,s) or capB[s]-z > upper(capA[s]-y,s):
            return False
        return (A % ga[s] == 0 and B % gb[s] == 0
                and (not gc[s] or (B-pivot*A) % gc[s] == 0))

    name = "nonzero reflection difference" if odd else "zero reflection difference"
    deadline = monotonic()+seconds
    roots,completed,visited,expanded,leaves = [],0,0,0,0
    survivors = []
    for t,k in enumerate(K):
        # Reflection negates every odd digit, so normalize the last one to +1.
        lead = 1 if odd or k%2==0 else -1
        A,B = -lead*w[t],-lead*v[t]
        if feasible(t,A,B):
            roots.append(k)
            stack = [(t,A,B,(1<<t) if lead>0 else 0,(1<<t) if lead<0 else 0)]
            while stack:
                s,A,B,pos,neg = stack.pop()
                visited += 1
                if visited % 4096 == 0 and monotonic()>deadline:
                    print(name, "INCOMPLETE at largest layer", k,
                          "completed roots",completed,"visited",visited,flush=True)
                    return False
                if not s:
                    assert A==B==0
                    leaves += 1
                    if len(survivors)<5:
                        survivors.append((pos,neg))
                    continue
                expanded += 1
                i = s-1
                for d in digits[i]:
                    aa,bb = A-d*w[i], B-d*v[i]
                    if feasible(i,aa,bb):
                        stack.append((i,aa,bb,pos|((d>0)<<i),neg|((d<0)<<i)))
        completed += 1

    print(name, "largest layers tested:",completed,"passed root filter:",len(roots),
          "visited feasible nodes:",visited,"expanded:",expanded,"leaves:",leaves)
    print("root layers:",roots if len(roots)<=150 else
          (roots[0],roots[-1],dict(Counter(k//100 for k in roots))))
    for pos,neg in survivors:
        d = [((pos>>i)&1)-((neg>>i)&1) for i in range(len(K))]
        assert sum(a*b for a,b in zip(w,d))==sum(a*b for a,b in zip(v,d))==0
        if odd:
            D = {k:(-1 if k%2 else 1)*z for k,z in zip(K,d) if z}
            print("odd-moment survivor only, D on lower layers:",D)
        else:
            S = sorted(j for k,z in zip(K,d) if z for j in (k,n-k))
            M = tuple(sum((-1 if j%2 else 1)*C[min(j,n-j)]*j**a for j in S)
                      for a in range(4))
            assert S and len(S)<n+1 and M==(0,0,0,0)
            print("CERTIFIED COUNTEREXAMPLE n, occupied layers, exact moments:",n,S,M)
    return leaves==0

even_excluded = exhaust(False,95)
odd_excluded = exhaust(True,170)
print("both branches exhausted without a nonconstant profile:",even_excluded and odd_excluded)
```
