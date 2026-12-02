```python
from bisect import bisect_right
from math import comb

# Classify every strict regional size pass without enumerating family members.
# Counts include all splits 1 <= a <= b of k. The r caps are s,...,n.
M = 128
singleton = doublets = anchored = strict = 0
for n in range(3, M+1):
    targets = [(k, 1 << (n-k), (n+k+1)//(k+2), (n-k)*(n-k-1))
               for k in range(2,n)]
    for m in range(n+1):
        L = n-m
        inside = [1]
        for r in range(1,n+1):
            inside.append(inside[-1] + (comb(m,r) if r<=m else 0))
        row = [0]*(n+1)
        for s in range(L+1):
            c = comb(L,s)
            row[s:] = [old+c*v for old,v in zip(row[s:],inside)]
            for k, bound, j, hh in targets:
                first = max(s,bisect_right(row,bound))
                if first>n:
                    continue
                splits = k//2
                strict += splits*(n-first+1)
                if first==1:
                    q = n if s else m
                    # Valid singletons require P-P subset of C-C, hence
                    # q <= |C-C| <= 1+h(h-1), h=n-k.
                    assert row[1]==q+1 and q>1+hh
                    singleton += splits
                    first += 1
                if first>n:
                    continue
                assert first>=2 and first>=j
                count = splits*(n-first+1)
                if s>=j or L<=2*s+min(n-2*j,(s+1)*k):
                    doublets += count
                elif (m,s)==(0,1):
                    assert row[first]==n+1 and n>1+hh
                    singleton += count
                else:
                    assert (m,s)==(1,1) and row[first]==2*n
                    # For each x != 0 the pair {0,x} must occur in >=2
                    # translates of C containing 0: a unique such translate
                    # misses some y, making {0,x} and {y} bad omissions.
                    # There are only h(h-1) incidences to cover 2(n-1).
                    assert 2*(n-1)>hh
                    anchored += count
assert strict==singleton+doublets+anchored
print("regional n<=128: strict size passes, doublet witnesses, singleton obstructions, anchored obstructions:",
      strict,doublets,singleton,anchored)

for n,a,b in [(7,1,3),(8,1,4)]:
    B = set(range(a)) | set(range(a+1,a+b+1))
    T = [{(x+i)%n for x in B} for i in range(n)]
    omissions = [set()]+[{x} for x in range(n)]
    bad = [(D,E) for D in omissions for E in omissions if all((D|E)&t for t in T)]
    print("n,B,N,benchmark,ordered bad omission pairs:",n,sorted(B),len(omissions),
          1<<(n-len(B)),[(sorted(D),sorted(E)) for D,E in bad])
```
