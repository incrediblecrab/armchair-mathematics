```python
from math import comb
from fractions import Fraction

# A cyclic word consists of j adjacent 12 tiles, with 0 through k zeros
# after each tile. Such a word blocks every split a+b=k simultaneously.
# Find the longest possible outside window containing at most 2s omissions.
checked = 0
for n in range(3, 21):
    mask = (1 << n) - 1
    best = {}
    for starts in range(1, 1 << n):
        seconds = ((starts << 1) & mask) | (starts >> (n-1))
        if starts & seconds:
            continue
        union = starts | seconds
        pos = [i for i in range(n) if (union >> i) & 1]
        j = len(pos)//2
        longest = max(y-x-1 for x,y in zip(pos,pos[1:]+[pos[0]+n]))
        # Rotations are enumerated, so use outside windows starting at 0.
        for k in range(max(2,longest),n):
            for s in range(j):
                key = (k,j,s)
                best[key] = max(best.get(key,-1),pos[2*s])
    for k in range(2,n):
        for j in range((n+k+1)//(k+2),n//2+1):
            for s in range(j):
                got = best[k,j,s]
                # s tiles and s+1 intervening/flanking gaps. Pack as many
                # as possible of the cycle's n-2j zeros into these gaps.
                want = 2*s + min(n-2*j,(s+1)*k)
                assert got == want, (n,k,j,s,got,want)
                checked += 1
print("exact cyclic window maxima agreeing with formula, n<=20:",checked)

# All-n size filter: V(L,t)=sum_{i<=t} C(L,i). For t>=2, k>=2,
# L>=t(k+2), we want V(L,t)<=2^(L-k). The density decreases with L.
# V(L,t)<=3^t(4/3)^L, so check the ratio (3/2)^L/(3^t 2^k)
# at the lower corners. It increases with k and t: the respective
# multiplicative gains are at least (3/2)^2/2 and (3/2)^4/3.
for t,k in [(3,2),(2,6)]:
    z = Fraction(3,2)**(t*(k+2))/(3**t*2**k)
    assert z >= 1
    print("binomial-filter induction seed (t,k,ratio):",t,k,z)
for k in range(2,6):
    L = 2*(k+2)
    V = 1+L+comb(L,2)
    assert V <= 1 << (L-k)
    print("remaining binomial-filter seed (L,t,k,V,bound):",L,2,k,V,1<<(L-k))

# The only low-budget regional exception needing more than the size
# filter or the doublets is m=1,s=1,r>=2. Here N=2n; all singletons
# occur. Validity would force n<=|C-C|<=max(1,4h-5), h=|C|=n-k.
# For h>=5 already 2^(h-1)>=4h-5, by induction. Check all smaller h
# not disposed of by N<=2^h or by the singleton difference bound.
exceptional = []
for h in range(1,5):
    for n in range(max(h+2,2**(h-1)+1),max(1,4*h-5)+1):
        k = n-h
        for a in range(1,k//2+1):
            b = k-a
            B = set(range(a)) | set(range(a+1,k+1))
            shifts = [{(x+t)%n for x in B} for t in range(n)]
            omissions = [set(),{0}] + [D for x in range(1,n) for D in ({x},{0,x})]
            assert len(omissions)==2*n>2**h
            bad = sum(all((D|E) & T for T in shifts)
                      for D in omissions for E in omissions)
            assert bad>0
            exceptional.append((n,a,b,bad))
print("all residual (n,a,b,ordered bad pairs) for m=s=1,r>=2:",exceptional)
```
