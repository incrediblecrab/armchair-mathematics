```python
from itertools import combinations
from math import gcd, isqrt, prod
from bisect import bisect_left, bisect_right
from collections import defaultdict, Counter
from time import monotonic

H = (0,1,4,10,11,14,17,28,32,43,47,51,52)
allS = list(combinations(H,6))
low = int("d020b092685408064c540140c0c10140000103601220a0944404a042942019402504101a20e008010400a090340b00c1100b0081c06107021006a02802c0800a01770a0410420848808400020100005c80e1054946104011740a04a00008182020a08880c026000c3910030002288310e406620408c110f0822002412400480c0205014000901266110a0009205c88d000022115c00600a590652207102083104011140242b08088c015303440510009108a08002a810402ac800001304402080000c40214280010f251803000074088a0c1bc341101",16)
complete = int("d0209082285008064c14014080c10140000103200220a09004000042100018402504101a20e008000400a090140300c0100b0081806107001006a0280080800a0137080410420048008400020000005c80e1054146104011740a04a00008182020008880c026000c3910010000288310a406620408c000f0022002402000480c0201014000900266110a0009205c88d0000201158006008590652205102083104011140042b08088c005303440510009108a080008810402ac800001300402000000c40214280010f251803000064088a0c1bc341101",16)
assert complete & ~low == 0 and (low ^ complete).bit_count() == 54
ids = [i for i in range(len(allS)) if (low ^ complete)>>i&1]
P = (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47)
clock = monotonic()

def possible_values(S,s,B):
    # For primitive (u,v), a prime occurring oddly in u+s*v must
    # occur in another factor, so divides some nonzero s-j.
    ds = [1]
    for p in P:
        if any((s-j)%p == 0 for j in S if j!=s):
            ds += [p*d for d in ds]
    lo,hi = -B+s,B*(1+s)
    A = []
    for d in ds:
        A.extend(d*k*k for k in range(1,isqrt(hi//d)+1))
        if lo<0:
            A.extend(-d*k*k for k in range(1,isqrt((-lo)//d)+1))
    return sorted(n for n in A if lo<=n<=hi)

def search(S,B):
    vals = {s:possible_values(S,s,B) for s in S}
    sets = {s:set(A) for s,A in vals.items()}
    # Predict costs after the u-range restriction; correctness does not
    # depend on anchor choice. Partition second anchor by its residue.
    a,b = min(combinations(S,2),key=lambda ab:
              len(vals[ab[0]])*len(vals[ab[1]])/(ab[1]-ab[0]) *
              min(1,(1+2/max(ab[0],1))*(ab[1]-ab[0])/(1+ab[1])))
    h = b-a
    by_res = [[] for _ in range(h)]
    for m in vals[b]:
        by_res[m%h].append(m)
    other = sorted(set(S)-{a,b},key=lambda j:len(vals[j])/(2+j))
    pts = []
    for n in vals[a]:
        vmin = max(1,-((B-n)//a)) if a else 1
        vmax = min(B,(n+B)//a) if a else B
        if vmin>vmax:
            continue
        row = by_res[n%h]
        for k in range(bisect_left(row,n+h*vmin),bisect_right(row,n+h*vmax)):
            v = (row[k]-n)//h
            if gcd(n,v)!=1:
                continue
            if any(n+(j-a)*v not in sets[j] for j in other):
                continue
            u = n-a*v
            assert -B<=u<=B and 1<=v<=B
            F = prod(u+j*v for j in S)
            if F>0 and (y:=isqrt(F))**2==F:
                pts.append((u,v,y))
    return sorted(pts)

def sf(n):
    assert n>0
    d,p = 1,2
    while p*p<=n:
        if n%p==0:
            odd = False
            while n%p==0:
                n //= p
                odd = not odd
            if odd:
                d *= p
        p = 3 if p==2 else p+2
    return d*n

def groups(u,v):
    dct = defaultdict(list)
    for j in range(57):
        n = u+j*v
        if n>0:
            dct[sf(n)].append(j)
    return dct

bench = [j for j in range(57) if isqrt(1+24*j)**2==1+24*j]
print("benchmark",bench)
print("branch x=-s: (s,largest positive group)",[(s,max(map(len,groups(-s,1).values()))) for s in H])
known = defaultdict(set)
bounds = Counter()
for B in (4096,32768,131072):
    done = 0
    for i in ids:
        if monotonic()-clock>242:
            break
        pts = search(allS[i],B)
        for u,v,y in pts:
            known[u,v].add(i)
        bounds[i] = B
        done += 1
    print("height",B,"finished",done,"elapsed",round(monotonic()-clock,1),flush=True)
    if done<len(ids):
        break
print("final height distribution",sorted(Counter(bounds.values()).items()))
print("nonbranch x by curves (i=lexicographic index)",sorted((uv,sorted(ii)) for uv,ii in known.items()))
seen = set().union(*known.values()) if known else set()
print("curves with finite nonbranch x",len(seen),"without one in searched box",sorted(set(ids)-seen))
for (u,v),ii in sorted(known.items()):
    G = groups(u,v)
    best = max(map(len,G.values()),default=0)
    print("x",(u,v),"largest group",best,
          "all six positive common-class in curves",
          [i for i in sorted(ii) if any(set(allS[i])<=set(J) for J in G.values())])
    for d,J in G.items():
        if len(J)>=13:
            a,q = d*u,d*v
            actual = [j for j in range(57) if a+j*q>=0 and isqrt(a+j*q)**2==a+j*q]
            assert set(J)<=set(actual) and len(actual)>len(bench)
            print("COUNTEREXAMPLE",a,q,57,"indices",actual,"roots",[isqrt(a+j*q) for j in actual])
```
