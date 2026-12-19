```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb

# Independent indexed count: inside each K-coset, the first available
# index is unused, in the four-row, or matched to a later index of
# the required difference. Multiply the eight local counting tables.
def pattern_counts(S):
    c = Counter(S)
    M = [sum(v//2 for v in c.values())] + [
        sum(min(c[x], c[x^d]) for x in range(32) if x < (x^d))
        for d in (1,2,3)]
    result = {}
    for d in range(4):
        for e in range(4):
            if M[d] < 5 or M[e] < 2 or (d == e and M[d] < 7):
                continue
            table = {(0,0,0,0): 1}
            for q in range(8):
                A = [x for x in S if x//4 == q]
                @lru_cache(None)
                def rec(mask):
                    if not mask:
                        return {(0,0,0,0): 1}
                    b = mask & -mask
                    x = A[b.bit_length()-1]
                    rem = mask ^ b
                    sub = rec(rem)
                    ans = Counter(sub)
                    for (i,j,t,r),v in sub.items():
                        if t < 4:
                            ans[i,j,t+1,r^x] += v
                    u = rem
                    while u:
                        z = u & -u
                        u ^= z
                        diff = x ^ A[z.bit_length()-1]
                        if diff not in (d,e):
                            continue
                        for (i,j,t,r),v in rec(rem^z).items():
                            if diff == d and i < 5:
                                ans[i+1,j,t,r] += v
                            if diff == e and j < 2:
                                ans[i,j+1,t,r] += v
                    return ans
                local = rec((1<<len(A))-1)
                new = Counter()
                for (i,j,t,r),v in table.items():
                    for (ii,jj,tt,rr),w in local.items():
                        if i+ii <= 5 and j+jj <= 2 and t+tt <= 4:
                            new[i+ii,j+jj,t+tt,r^rr] += v*w
                table = new
                rec.cache_clear()
            result[d,e] = table[5,2,4,d^e]
    return M,result

# The lift of site 4q+b uses the three binary digits of q as entries
# 0 or 1 in C4, and the two digits of b as coordinates in C2^2.
def indexed_counts(S):
    dp = [Counter() for _ in range(13)]
    dp[0][(0,0,0,0)] = 1
    for n,x in enumerate(S,1):
        q,b = divmod(x,4)
        for t in range(min(n,12),0,-1):
            for (i,j,k,a),v in dp[t-1].items():
                dp[t][(i+(q&1))%4,(j+((q>>1)&1))%4,(k+(q>>2))%4,a^b] += v
    assert all(sum(layer.values()) == comb(len(S),t) for t,layer in enumerate(dp))
    return tuple(dp[t][0,0,0,0] for t in (4,12))

simple = {
    2: ([[0,1,2]]*3 + [[0,d] for d in (1,1,2,2,3)], [12,20]),
    3: ([[0,1,2]] + [[0,d] for d in (1,1,1,2,2,3,3)], [4,16,24]),
    4: ([[0,d] for d in (1,1,1,2,2,3,3)] + [[0]], [0,4,12,20])
}
tests = []
for m,(fibers,P) in simple.items():
    R = sum(1<<(4*q+b) for q,B in enumerate(fibers) for b in B)
    tests.append((f"simple m={m}",R,P))
tests += [("nontrivial miss m=3",3934318316,[3,3,3]),
          ("nontrivial miss m=4",327094547,[0,0,0,0])]
for name,R,P in tests:
    S = [x for x in range(32) if R>>x&1] + P*2
    assert len(S)==23
    M,counts = pattern_counts(S)
    n4,n12 = indexed_counts(S)
    if name.startswith("simple"):
        assert n4 == 0
    assert bool(sum(counts.values())) == (name == "simple m=2")
    print(name, "residual mask",R,"doubled sites",P,"M[0..3]",M,
          "positive indexed patterns by (d,e)",{k:v for k,v in counts.items() if v},
          "(N4,N12)",(n4,n12))

for m,h in [(2,[]),(3,[56423485440,14126092288]),
            (4,[185981644800,3586996711424,558584513536,125726720])]:
    total = comb(32,23-2*m)*comb(31+m,m)
    print("m",m,"total",total,"certified by pattern",total-sum(h),"missed",sum(h))
```
