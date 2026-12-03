```python
from itertools import product, permutations, combinations_with_replacement
from collections import Counter
from math import comb, prod

def add(a,b):
    return 9*((a//9+b//9)%9)+(a%9+b%9)%9

def neg(a):
    return 9*(-(a//9)%9)+(-(a%9))%9

def scale(k,a):
    return 9*((k*(a//9))%9)+(k*(a%9)%9)

def selections(k):
    for a,b,c in product(range(min(k,8)+1),repeat=3):
        t=k-a-b-c
        if 0<=t<=8:
            yield a,b,c,t

def spat(P,j):
    return (9*(sum(n*(s//9) for s,n in zip(P,j))%9)
              +sum(n*(s%9) for s,n in zip(P,j))%9)

j8=list(selections(8))
j9=list(selections(9))
weights={w for h in ((26,26,17,8),(26,17,17,17)) for w in permutations(h)}
def viable(v):
    return tuple(sorted(n for n in v.values() if n)) in ((8,17,26,26),(17,17,17,26))

tot=Counter()
minimum=None
maximum=0
for d in range(81):
    P=(0,9,1,d)
    if any(spat(P,j)==0 for j in j9):
        continue
    tot["normalized supports"]+=1
    # If the removed block misses P, choose an indexed g of that block.
    # Count 9-zeros through g using exactly eight of the 32 old terms.
    cnt=Counter()
    for j in j8:
        cnt[neg(spat(P,j))]+=prod(comb(8,t) for t in j)
    for g in set(range(81))-set(P):
        assert cnt[g]>0
        assert all(g!=neg(scale(8,a)) for a in P)
        tot["off-support extensions"]+=1
        minimum=cnt[g] if minimum is None else min(minimum,cnt[g])
        maximum=max(maximum,cnt[g])
    # If Q meets a, remove a^9. An extremal complement must contain
    # the other three eightfold sites and one site b of multiplicity 8.
    # Hence Q=a b^8; check every permissible b.
    for a in P:
        for b in set(range(81))-(set(P)-{a}):
            assert (add(a,scale(8,b))==0)==(a==b)
            tot["on-support add-back choices"]+=1
    for h in weights:
        v=Counter(dict(zip(P,h)))
        assert viable(v)
        for a in P:
            for b in range(81):
                if a==b: continue
                u=v.copy(); u[a]-=1; u[b]+=1
                assert not viable(u)
                tot["nontrivial singleton swaps excluded"]+=1
        for a,b in combinations_with_replacement(P,2):
            for c in range(81):
                e=add(add(a,b),neg(c))
                if c>e or (c,e)==tuple(sorted((a,b))): continue
                u=v.copy(); u[a]-=1; u[b]-=1; u[c]+=1; u[e]+=1
                assert not viable(u)
                tot["nontrivial two-pair replacements excluded"]+=1
print(dict(tot))
print("off-support indexed 9-zeros through the new term: min",minimum,"max",maximum)

# Check the other sharp 161-term outcome. Distinguish the last term
# (1,1,1) from the 107 basis terms and the 53 indexed zeros.
def N(k):
    result=0
    for last,i,b,c in product(range(2),range(2),range(54),range(54)):
        zeros=k-last-i-b-c
        if 0<=zeros<=53 and (last+i)%2==(last+b)%54==(last+c)%54==0:
            result+=comb(53,zeros)*comb(53,b)*comb(53,c)
    return result
print("53 zeros, e1, 53 e2, 53 e3, (1,1,1): length 161, N54 =",N(54),"N108 =",N(108))
```
