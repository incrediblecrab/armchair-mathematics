```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from time import monotonic

# Pair pentagons along a perfect matching X of their 5-regular,
# 5-edge-connected quotient (Tutte). Contract each pair to an 8-port
# gadget. Color all external joins ordinary 0; leave X unrestricted.
# At any gadget, pair its 8 external ports arbitrarily. The resulting
# global transition circuits can be oriented, even with loops. Each
# local port pair then has opposite bits, as do the ends of every join.
# Choose subsequent pairings AFTER earlier orientation bits are known.
# Can such a local strategy guarantee compatible strong-color caps?

def pairings(rest):
    if not rest:
        yield ()
        return
    a = rest[0]
    for b in rest[1:]:
        for t in pairings(tuple(i for i in rest if i not in (a,b))):
            yield ((a,b),)+t

P = list(pairings(tuple(range(8))))
O = [tuple(x for x in range(256)
           if all(((x>>a)^(x>>b))&1 for a,b in p)) for p in P]
M = [sum(1<<x for x in row) for row in O]
assert len(P)==105 and all(len(row)==16 for row in O)
FULL = (1<<256)-1

def winning(good):
    return next((i for i,m in enumerate(M) if not m & ~good),-1)

# X joins vertex 0 of each pentagon. External ports 0..3 correspond
# to vertices 1..4 of the first pentagon, 4..7 likewise on the second.
# No rim edge can use 0 because it touches an external port.
def strong(c):
    return (1<<(c-2)) if c>=2 else 0

rims = [r for r in product(range(1,6),repeat=5)
        if all(r[i]!=r[i-1] for i in range(5))
        and all(r.count(c)<=1 for c in range(2,6))]
choices = []
for r in rims:
    masks = tuple(strong(r[i-1])|strong(r[i]) for i in range(5))
    for c in range(6):
        if c<2 and c in (r[-1],r[0]):
            continue
        if c>=2 and any(c==r[i] for i in (0,1,3,4)):
            continue
        choices.append((masks[1:], 16*c+masks[0], r))

@lru_cache(None)
def signatures(caps):
    out={}
    for need,s,r in choices:
        if s not in out and all(not n&~h for n,h in zip(need,caps)):
            out[s]=r
    return out

friends=[sum(1<<(16*(s//16)+m) for m in range(16) if not m&(s%16))
         for s in range(96)]
@lru_cache(None)
def friendset(S):
    out=0
    while S:
        lo=S&-S
        out|=friends[lo.bit_length()-1]
        S^=lo
    return out

def caps(roles, local):
    # Role (neg,pos) contributes its neg or pos mask to a port's cap.
    # Require disjoint masks so opposite ends have disjoint strong caps.
    return tuple(sum(role[(x>>i)&1] for role,x in zip(roles,local))
                 for i in range(4))

def edge(u,v):
    return min(u,v),max(u,v)

E=[edge(k+i,k+(i+1)%5) for k in (0,5) for i in range(5)]+[(0,5)]
E += [(k+i,10+4*(k//5)+i-1) for k in (0,5) for i in range(1,5)]

def verify(roles,bits):
    A,B=(caps(roles,tuple((x>>shift)&15 for x in bits)) for shift in (0,4))
    L,R=signatures(A),signatures(B)
    s,t=next((s,t) for s in L for t in R if friends[s]>>t&1)
    C=L[s]+R[t]+(s//16,)+(0,)*8
    for c in range(6):
        F={e for e,a in zip(E,C) if a==c}
        U={v for e in F for v in e}
        assert len(U)==2*len(F)
        if c>=2:
            assert {e for e in E if e[0] in U and e[1] in U}==F
    for k,H in ((0,A),(5,B)):
        for i in range(1,5):
            assert not (strong(C[k+i-1])|strong(C[k+i]))&~H[i-1]
    return ''.join(map(str,C[:11]))

@lru_cache(None)
def goodlast(L,R):
    # low 4 bits of the final orientation select first-gadget-half
    # state, high 4 bits select second-half state.
    return sum(sum(1<<i for i,a in enumerate(L) if a&b)<<(16*j)
               for j,b in enumerate(R))

def try_roles(roles):
    d=len(roles)
    flat=[z for pair in roles for z in pair]
    assert sum(flat)==15 and all((a&b)==0 for a,b in combinations(flat,2))
    t0=monotonic()
    left,right={},{}
    for pref in product(range(16),repeat=d-1):
        a=tuple(sum(1<<s for s in signatures(caps(roles,pref+(k,))))
                for k in range(16))
        left[pref]=tuple(friendset(s) for s in a)
        right[pref]=a
    policy={}
    @lru_cache(None)
    def visit(pref):
        if len(pref)==d-1:
            good=goodlast(left[tuple(x&15 for x in pref)],right[tuple(x>>4 for x in pref)])
        else:
            good=sum(1<<x for x in range(256) if visit(pref+(x,))>=0)
        ch=winning(good)
        if ch>=0:
            policy[pref]=ch
        return ch
    root=visit(())
    first=sum((x,) in policy for x in range(256))
    print("roles",roles,"pairable first-bit outcomes",first,"of 256",
          "best guaranteed-first-pairing coverage",
          max(sum((x,) in policy for x in row) for row in O),
          "winning root",P[root] if root>=0 else None,
          "seconds",round(monotonic()-t0,2),flush=True)
    if root>=0:
        leaves=[]
        def check(pref):
            if len(pref)==d:
                leaves.append(verify(roles,pref))
                return
            for x in O[policy[pref]]:
                check(pref+(x,))
        check(())
        print("UNIVERSAL gadget strategy","verified leaves",len(leaves),
              "distinct rim/X words",len(set(leaves)),"first",leaves[0],
              "root index",root,"second indices in ascending first-outcome order",
              [policy[(x,)] for x in O[root]],flush=True)
        return True
    visit.cache_clear()
    goodlast.cache_clear()
    return False

# Two bits can select one available color from each of two pairs,
# or one color from a singleton/triple split, etc. Enumerate inequivalent
# distributions of four colors among the four signed bit positions.
def two_roles():
    seen=set()
    for assign in product(range(4),repeat=4):
        counts=tuple(assign.count(i) for i in range(4))
        key=tuple(sorted((tuple(sorted(counts[:2])),tuple(sorted(counts[2:])))))
        if key in seen or any(sum(v)==0 for v in key):
            continue
        seen.add(key)
        masks=tuple(sum(1<<c for c in range(4) if assign[c]==i) for i in range(4))
        yield (masks[:2],masks[2:])
        if key[0]!=key[1]:
            yield (masks[2:],masks[:2])

won=any(try_roles(roles) for roles in two_roles())
if not won:
    # Three bits: one controls two colors, the other two control
    # single colors. Test both sign patterns and all round positions.
    for doubled in ((1,2),(0,3)):
        for k in range(3):
            roles=[(0,4),(0,8)]
            roles.insert(k,doubled)
            if try_roles(tuple(roles)):
                won=True
                break
        if won:
            break
print("universal adaptive orientation strategy found",won,flush=True)
```
