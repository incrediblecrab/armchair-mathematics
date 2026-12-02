```python
from collections import Counter, defaultdict

# Coordinates in the simple coroot basis, with alpha_1 short.
# (a,b,c,d,h,k) acts by (a*u+b*v+h, c*u+d*v+k).
E = (1,0,0,1,0,0)
S = ((1,-1,0,-1,1,2), (-1,1,0,1,0,0), (1,0,3,-1,0,0))
D = ((1,0),(0,1),(1,3),(2,3),(1,1),(1,2))

def mul(g,h):
    a,b,c,d,u,v = g
    A,B,C,F,U,V = h
    return (a*A+b*C,a*B+b*F,c*A+d*C,c*B+d*F,a*U+b*V+u,c*U+d*V+v)

params = sorted(((a,n-a) for n in range(1,5) for a in range(n+1)),
                key=lambda ab: (10*ab[0]+6*ab[1],ab))
word = {E:""}
layer = [E]
for _ in range(max(6+10*a+6*b for a,b in params)):
    nxt = []
    for g in layer:
        for i,s in enumerate(S):
            h = mul(g,s)
            if h not in word:
                word[h] = word[g]+str(i)
                nxt.append(h)
    layer = nxt

length = {g:len(v) for g,v in word.items()}
F = [g for g in word if g[4:] == (0,0)]
assert len(F) == 12

# Strong exchange: delete every position of one reduced word, including
# deletions that give nonreduced words. For g=v*s, extend deletions of v by s.
down = {E:()}
for g in word:
    if g == E:
        continue
    s = S[int(word[g][-1])]
    v = mul(g,s)
    down[g] = (v,)+tuple(mul(h,s) for h in down[v])
    assert len(set(down[g])) == length[g]
    assert all(length[h] < length[g] for h in down[g])

def embedding(x,z):
    positions = []
    for j in range(length[z]-1,-1,-1):
        h = mul(x,S[int(word[z][j])])
        if length.get(h,10**6) < length[x]:
            x = h
            positions.append(j+1)
    assert x == E
    return positions[::-1]

print("a b L |P| zero positive_above_zero detected misses max_defect rising_maxlift_edges")
examples = {}
for a,b in params:
    u,v = 2*a+b,3*a+2*b
    tr = (1,0,0,1,u,v)
    double = {mul(mul(f,tr),h) for f in F for h in F}
    L = max(length[g] for g in double)
    tops = [g for g in double if length[g] == L]
    assert len(tops) == 1 and L == 6+10*a+6*b
    w, = tops

    I = {E}
    for i in word[w]:
        I |= {mul(h,S[int(i)]) for h in I}
    fibers = defaultdict(list)
    for g in I:
        fibers[g[4:]].append(g)
    P = set(fibers)
    assert all(len(f) == 12 for f in fibers.values())
    lift = {p:max(f,key=length.__getitem__) for p,f in fibers.items()}
    M = set(lift.values())
    assert all(length[mul(g,s)] < length[g] for g in M for s in S[1:])

    hist = [Counter(i*y-j*x for x,y in P) for i,j in D]
    lines = {(x,y):tuple(H[i*y-j*x]-1 for (i,j),H in zip(D,hist)) for x,y in P}
    defect = {g:6+sum(lines[g[4:]])-L for g in I}
    assert min(defect.values()) == 0

    # Check every full-group degree independently, and enumerate genuine
    # upward reflection neighbors whose endpoints are both maximal lifts.
    degree = {g:len(down[g]) for g in I}
    up = defaultdict(list)
    for z in I:
        for h in down[z]:
            degree[h] += 1
            if z in M and h in M:
                up[h].append(z)
    assert all(degree[g] == L+defect[g] for g in I)

    # Propagate positive witnesses down full-group Bruhat covers. This
    # checks [x,w], not just the vertices that happen to be maximal lifts.
    witness = {g:g for g in I if defect[g] > 0}
    key = lambda g:(length[g],word[g])
    for g in sorted(I,key=key,reverse=True):
        if g not in witness:
            continue
        z = witness[g]
        for h in down[g]:
            if length[h]+1 == length[g] and (h not in witness or key(z)<key(witness[h])):
                witness[h] = z

    zero = {x for x in M if not defect[x]}
    exposed = zero & witness.keys()
    detected = {x for x in zero if any(defect[h]>0 for h in up[x])}
    assert detected <= exposed
    misses = exposed-detected
    rises = sum(defect[h]>defect[x] for x in M for h in up[x])
    print(a,b,L,len(P),len(zero),len(exposed),len(detected),len(misses),
          max(defect.values()),rises)

    for name,pool in (("hit",misses),("detected",detected)):
        if pool and name not in examples:
            x = min(pool,key=key)
            z = lift[witness[x][4:]]
            def desc(g):
                return (word[g],g[4:],lines[g[4:]],degree[g],defect[g])
            examples[name] = ((a,b),desc(w),desc(x),desc(z),
                              embedding(x,z),embedding(z,w),
                              [desc(h) for h in sorted(up[x],key=key)])

print("direction order:",D)
for name in ("hit","detected"):
    if name in examples:
        ab,w,x,z,xz,zw,neighbors = examples[name]
        print(name,ab,"(reduced word, point, six line counts, full degree, defect)")
        print("w",w,"\nx",x,"\nz",z)
        print("subword positions, one-based: x in z",xz,"; z in w",zw)
        print("all upward maximal-lift neighbors of x:")
        for h in neighbors:
            print(h)
```
