```python
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import permutations, product

# Complete the stabilized-dimension test: the previous high-dimensional
# frontier was internal to ONE strongly connected component. Dimension
# can also reach three by adding dimensions from DIFFERENT components.
catalog = """
00000.10000.10000 10000.00000.10000 00000.11000.11000 10000.10000.11000
11000.00000.11000 00000.11100.11100 10000.11000.11100 11000.10000.11100
11100.00000.11100 00000.11110.11110 10000.11100.11110 11000.11000.11110
11000.11000.21100 11100.10000.11110 11110.00000.11110 00000.11111.11111
10000.11110.11111 11000.11100.11111 11000.11100.21110 11100.11000.11111
11100.11000.21110 11110.10000.11111 11111.00000.11111 11000.11110.21111
11000.21100.22110 11100.11100.21111 11100.11100.22110 11110.11000.21111
21100.11000.22110 11000.21110.22111 11100.11110.22111 11100.21100.22111
11110.11100.22111 21100.11100.22111 21110.11000.22111 11000.22110.22211
11100.21110.22211 11110.11110.22211 21100.21100.22211 21110.11100.22211
22110.11000.22211 11100.22110.32211 22110.11100.32211 22110.22110.33222
"""
A = [tuple(map(int,s.replace(".",""))) for s in catalog.split()]
def flag(p):
    return p[10],(p[:5],p[5:10],tuple(p[10]-x for x in reversed(p[10:])))
def euler(f,g):
    v,X = f
    w,Y = g
    return v*w+sum(x*(y-z) for a,b in zip(X,Y)
                   for x,y,z in zip(a,b,(w,)+b[:-1]))
F = list(map(flag,A))
E = [[int(i==j)-euler(f,g) for j,g in enumerate(F)] for i,f in enumerate(F)]
out = [sum(1<<j for j,x in enumerate(row) if x) for row in E]
inc = [sum(1<<j for j in range(len(A)) if E[j][i]) for i in range(len(A))]
def ids(S):
    while S:
        b = S & -S
        yield b.bit_length()-1
        S -= b
@cache
def reach(S):
    z = 0
    for i in ids(S):
        z |= out[i]
    return z
def rank(S):
    V = list(ids(S))
    return 1-len(V)+sum(E[i][j] for i in V for j in V)
def ears(S):
    first = reach(S) & ~S
    last = 0
    for i in ids(S):
        last |= inc[i]
    todo = [(j,1<<j,S|first) for j in ids(first)]
    while todo:
        j,P,blocked = todo.pop()
        if (1<<j)&last:
            yield P
        else:
            todo.extend((k,P|(1<<k),blocked|out[j]) for k in ids(out[j]&~blocked))
cycles = set()
for i in range(len(A)):
    for P in ears(1<<i):
        S = P|(1<<i)
        if all((out[j]&S).bit_count()==1 for j in ids(S)):
            cycles.add(S)
one = sorted(S for S in cycles if rank(S)==1)
two = {S for S in cycles if rank(S)==2}
for S in one:
    for P in ears(S):
        if rank(S|P)==2:
            two.add(S|P)
assert (len(one),len(two))==(436,4164)

@cache
def boundary(S):
    return tuple(map(sum,zip(*(A[i] for i in ids(S)))))
def add(*p):
    return tuple(map(sum,zip(*p)))
def separate(S,H):
    return not (S&H) and not (reach(S)&H and reach(H)&S)
def acyclic(groups):
    left = list(groups)
    while left:
        for i,S in enumerate(left):
            if all(not reach(H)&S for H in left if H!=S):
                left.pop(i)
                break
        else:
            return False
    return True

witness = {}
multiplicity = Counter()
def record(label,*masks):
    p = add(*(boundary(s) for s in masks))
    witness.setdefault(label,{}).setdefault(p,masks)
    multiplicity[label] += 1

# Component of dimension >=2 plus another cyclic component. Dimension
# two in a rank-one support requires EVERY cycle vertex at least twice.
adj = {S:set() for S in one}
for i,S in enumerate(one):
    for H in one[i+1:]:
        if separate(S,H):
            adj[S].add(H)
            adj[H].add(S)
            record("double cycle + cycle",S,S,H)
            record("double cycle + cycle",S,H,H)
    for H in two:
        if separate(S,H):
            record("rank-two component + cycle",H,S)

# Three one-dimensional components. Pairwise compatibility alone is
# insufficient: the condensation might be an oriented triangle.
pairwise = 0
for S in one:
    for H in adj[S]:
        if S<H:
            for J in adj[S]&adj[H]:
                if H<J:
                    pairwise += 1
                    if acyclic((S,H,J)):
                        record("three separate cycles",S,H,J)
print("Pairwise-compatible triples and genuinely separate triples:",
      pairwise,multiplicity["three separate cycles"])
print("Mask-multiset counts:",sorted(multiplicity.items()),flush=True)

# Exact uncapped tensor multiplicities: [x^(nu+rho)] A_(lambda+rho) s_mu.
# Weight multiplicities of s_mu are ordinary Kostka numbers.
@cache
def kostka(shape,w):
    if not w:
        return int(not shape)
    if len(shape)>len(w) or sum(shape)!=sum(w):
        return 0
    if any(sum(shape[:j])<sum(w[:j]) for j in range(1,len(w)+1)):
        return 0
    if len(w)==1:
        return 1
    target = sum(shape)-w[0]
    return sum(kostka(tuple(x for x in r if x),w[1:])
               for r in product(*(range(y,x+1) for x,y in zip(shape,shape[1:]+(0,))))
               if sum(r)==target)

W = [(p,(-1)**sum(p[i]>p[j] for i in range(5) for j in range(i+1,5)))
     for p in permutations(range(5))]
@cache
def lr(p):
    a,b,v = p[:5],p[5:10],p[10:]
    if sum(a)<sum(b):
        a,b = b,a
    a = tuple(x+4-i for i,x in enumerate(a))
    v = tuple(x+4-i for i,x in enumerate(v))
    shape = tuple(x for x in b if x)
    ans = 0
    for perm,sgn in W:
        w = tuple(v[i]-a[perm[i]] for i in range(5))
        if min(w)>=0:
            ans += sgn*kostka(shape,tuple(sorted((x for x in w if x),reverse=True)))
    return ans

assert all(lr(p)==1 for p in A)
allp = sorted(set().union(*(set(d) for d in witness.values())))
for label,d in sorted(witness.items()):
    hist = Counter(lr(p) for p in d)
    print(label,"distinct boundaries",len(d),"exact unit coefficients",sorted(hist.items()))
    p = min(d,key=lambda p:(lr(p),sum(p[10:]),p))
    print("  minimum example:",(p[:5],p[5:10],p[10:]),"c =",lr(p),
          "zero-based atom lists:",[list(ids(S)) for S in d[p]])
bad = [p for p in allp if lr(p)<=3]
print("Distinct multi-component obstructions:",len(allp),
      "with unit coefficient <=3:",len(bad))
for p in bad[:12]:
    print("candidate",p,lr(p),[(label,d[p]) for label,d in witness.items() if p in d])
h = sha256()
for p in allp:
    h.update((",".join(map(str,p))+":"+str(lr(p))+"\n").encode("ascii"))
print("Cross-component boundary/count SHA-256:",h.hexdigest())
```
