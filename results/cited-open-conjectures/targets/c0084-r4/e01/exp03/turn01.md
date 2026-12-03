```python
from collections import defaultdict
from functools import cache
from itertools import product

# Coordinates of p are (<alpha_1,p>, <alpha_2,p>), with alpha_1 short.
roots = ((1,0), (0,1), (1,1), (2,1), (3,1), (3,2))
coroots = ((2,-3), (-1,2), (-1,3), (1,0), (1,-1), (0,1))
O, E = (0,0), (1,0,0,1)

def add(p,q):
    return p[0]+q[0], p[1]+q[1]

def act(A,p):
    a,b,c,d = A
    x,y = p
    return a*x+b*y, c*x+d*y

def mm(A,B):
    a,b,c,d = A
    e,f,g,h = B
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h

def mul(g,h):
    p,A = g
    q,B = h
    return add(p,act(A,q)), mm(A,B)

def inverse(g):
    (x,y),(a,b,c,d) = g
    D = a*d-b*c
    B = (d*D,-b*D,-c*D,a*D)
    return act(B,(-x,-y)), B

def reflection(alpha,h):
    a,b = alpha
    x,y = h
    assert a*x+b*y == 2
    return 1-x*a,-x*b,-y*a,1-y*b

R = tuple(map(reflection,roots,coroots))
S = ((coroots[-1],R[-1]), (O,R[0]), (O,R[1]))
identity, w0 = (O,E), (O,(-1,0,0,-1))
F = {E}
while True:
    more = {mm(A,B) for A in F for B in R[:2]} - F
    if not more:
        break
    F.update(more)
assert len(F) == 12

@cache
def length(g):
    (x,y),(c,d,e,f) = g
    # Iwahori-Matsumoto: the indicator tests A^{-1}alpha < 0.
    return sum(abs(a*x+b*y - int(a*c+b*e < 0 or a*d+b*f < 0))
               for a,b in roots)

@cache
def word(g):
    if g == identity:
        return ()
    for i,s in enumerate(S):
        h = mul(g,s)
        if length(h) == length(g)-1:
            return word(h)+(i,)
    raise AssertionError(("no descent",g))

def digits(g):
    return ''.join(map(str,word(g))) or 'e'

@cache
def projected_interval(g):
    P = {O}
    for i in reversed(word(g)):
        t,A = S[i]
        P |= {add(t,act(A,p)) for p in P}
    return frozenset(P)

def full_interval(g):
    I = {identity}
    for i in word(g):
        I |= {mul(h,S[i]) for h in I}
    return I

@cache
def maximal(p):
    fibre = [(p,A) for A in F]
    g = max(fibre,key=length)
    assert sum(length(h)==length(g) for h in fibre) == 1
    return g

def line(h,p):
    return h[0]*p[1]-h[1]*p[0]

def is_reflection(g):
    t,A = g
    return A in R and line(coroots[R.index(A)],t) == 0

def subword_positions(x,y):
    kept = []
    for j in reversed(range(len(word(y)))):
        h = mul(x,S[word(y)[j]])
        if length(h) < length(x):
            kept.append(j+1)
            x = h
    assert x == identity
    return tuple(reversed(kept))

print("a b i | length cosets positive zero zero_with_positive_above "
      "with_positive_eligible_neighbor misses")
best = {}
totals = [0]*6
for a,b,i in product(range(1,4),range(1,4),(1,2)):
    v = mul(S[i],((-a,-b),E))
    w = mul(v,w0)
    L = length(w)
    assert length(v) == 10*a+6*b-1 and L == length(v)+6
    P = projected_interval(w)
    I = full_interval(w)
    assert I == {(p,A) for p in P for A in F} and maximal(w[0]) == w

    lines = [defaultdict(list) for _ in roots]
    for j,h in enumerate(coroots):
        for p in P:
            lines[j][line(h,p)].append(p)
    counts = {p:tuple(len(lines[j][line(h,p)])-1 for j,h in enumerate(coroots))
              for p in P}
    q = {p:6+sum(counts[p])-L for p in P}
    assert min(q.values()) == 0 and q[w[0]] == 0
    assert 12*sum(q.values()) == sum(2*length(g)-L for g in I)

    zero = {p for p in P if q[p]==0}
    positive = P-zero
    witness = {}
    for r in sorted(positive,key=lambda r:(length(maximal(r)),r)):
        # The lower interval of a maximal lift is a union of whole fibres.
        for p in projected_interval(maximal(r)) & zero:
            witness.setdefault(p,r)
    caught = 0
    for p,r in sorted(witness.items()):
        x,z = maximal(p),maximal(r)
        neighbors = []
        for j,h in enumerate(coroots):
            B = mm(R[j],x[1])
            for t in lines[j][line(h,p)]:
                y = maximal(t)
                if y[1] == B and length(y)>length(x):
                    neighbors.append(t)
        assert len(neighbors) == len(set(neighbors))
        detected = any(q[t]>0 for t in neighbors)
        caught += detected
        kind = 'detected' if detected else 'miss'
        score = (L,len(neighbors),length(z)-length(x),length(x),a,b,i,p,r)
        if kind not in best or score < best[kind][0]:
            best[kind] = (score,(a,b,i),w,p,r,sorted(neighbors),counts,q)
    row = (len(P),len(positive),len(zero),len(witness),caught,len(witness)-caught)
    totals = [s+n for s,n in zip(totals,row)]
    print(a,b,i,"|",L,*row)
print("totals across tops:",*totals)

if best:
    kind = 'miss' if 'miss' in best else 'detected'
    _,params,w,p,r,neighbors,counts,q = best[kind]
    x,z = maximal(p),maximal(r)
    I = full_interval(w)
    xinv = inverse(x)
    literal_neighbors = {g[0] for g in I if g==maximal(g[0]) and
                         length(g)>length(x) and is_reflection(mul(g,xinv))}
    assert literal_neighbors == set(neighbors)
    print("example type:",kind,"parameters:",params,"top word:",digits(w))
    print("1-based subword positions: x in witness",subword_positions(x,z),
          "witness in top",subword_positions(z,w))
    print("root order:",roots)
    for label,t in [('x',p),('witness',r)]+[('upward maximal neighbor',n) for n in neighbors]:
        g = maximal(t)
        gi = inverse(g)
        degree = sum(is_reflection(mul(y,gi)) for y in I)
        assert degree == 6+sum(counts[t])
        print(label,"p",t,"finite matrix",g[1],"word",digits(g),"length",length(g),
              "strings",counts[t],"ambient degree",degree,"defect",q[t])
```
