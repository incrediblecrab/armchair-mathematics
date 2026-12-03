```python
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((i,) + tail for i in range(min(n, cap), 0, -1)
                 for tail in parts(n-i, i))

@cache
def hooks(p):
    return Counter((w-j, 1+sum(v >= j for v in p[i+1:]))
                   for i,w in enumerate(p) for j in range(1,w+1))

def star(p, w, N):
    return tuple(x for x in (w-v for v in reversed(p+(0,)*(N-len(p)))) if x)

counts = Counter()
hard = []
for n in range(1,13):
    ps = parts(n,n)
    for L in ps:
        for M in ps:
            if not all(x >= y for x,y in zip(accumulate(L),accumulate(M))):
                continue
            w,N = L[0],len(M)
            assert len(L) <= N
            S,T = star(L,w,N),star(M,w,N)
            den = hooks(L)-hooks(S)
            num = hooks(S)-hooks(L)
            m = sum(S)
            assert m == w*N-n == sum(T)
            counts['total'] += 1
            if m <= 12:
                counts['already covered (including empty)'] += 1
            elif not den:
                counts['new size, direct transfer'] += 1
            else:
                counts['new size, uncancelled'] += 1
                hard.append((L,M,S,T,tuple(sorted(den.elements())),tuple(sorted(num.elements()))))
print(dict(counts))
print('uncancelled by source size', sorted(Counter(sum(h[0]) for h in hard).items()))
print('uncancelled by complement size', sorted(Counter(sum(h[2]) for h in hard).items()))
print('residual denominator length',sorted(Counter(len(h[4]) for h in hard).items()))
print('distinct (source, rectangle) for uncancelled:',len({(L,len(M)) for L,M,*_ in hard}))
for L,M,S,T,den,num in sorted(hard,key=lambda h:(-len(h[4]),sum(h[2]),h[0],h[1]))[:8]:
    print('source',L,M,'complement',S,T,'denominator',den,'numerator length',len(num))
```
