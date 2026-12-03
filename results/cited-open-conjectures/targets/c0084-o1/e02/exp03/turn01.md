```python
from collections import Counter
from functools import cache
from math import gcd

# Coordinates are evaluations of the short and long simple roots.
# Points P are scaled by 6; the fundamental alcove contains O=(1,1).
I = (1, 0, 0, 1)
S = ((-1, 0, 3, 1), (1, 1, 0, -1))
roots = ((1,0), (0,1), (1,1), (2,1), (3,1), (3,2))
O = (1, 1)

def mul(A, B):
    a,b,c,d = A
    e,f,g,h = B
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)

def act(A, p):
    a,b,c,d = A
    x,y = p
    return (a*x+b*y, c*x+d*y)

def row(p, A):
    a,b,c,d = A
    x,y = p
    return (x*a+y*c, x*b+y*d)

def dot(p, q):
    return p[0]*q[0] + p[1]*q[1]

def det(A):
    return A[0]*A[3]-A[1]*A[2]

def inv(A):
    a,b,c,d = A
    s = det(A)
    return (s*d,-s*b,-s*c,s*a)

G = [I]
for u in G:
    for s in S:
        v = mul(u,s)
        if v not in G:
            G.append(v)
ix = {u:i for i,u in enumerate(G)}
assert len(G) == 12

def length(P):
    return sum(abs(dot(a,P)//6) for a in roots)

# Type i=(u,v): u is the finite chamber, v the finite part of w.
# In this type, P=u(6m+f1,6n+f2), independently m,n >= 0.
# The coroot lattice is Z^2 here (Cartan determinant 1).
types = [(u,v) for u in G for v in G]
frac, base = [], []
for u,v in types:
    f = tuple(x % 6 for x in act(mul(inv(u),v), O))
    assert min(f)>0 and all(dot(a,f)%6 for a in roots)
    frac.append(f)
    base.append(length(act(u,f)))

def point(p):
    i,m,n = p
    f,g = frac[i]
    return act(types[i][0], (6*m+f,6*n+g))

def affine(p):
    i,m,n = p
    v = types[i][1]
    X,Y = point(p)
    x,y = act(v,O)
    assert (X-x)%6 == (Y-y)%6 == 0
    return ((X-x)//6,(Y-y)//6), v

def L(p):
    i,m,n = p
    return base[i]+10*m+6*n

refs = []
for r in G:
    if det(r) != -1:
        continue
    a,b,c,d = r
    h = (1-a,-c) if (1-a,-c)!=(0,0) else (-b,1-d)
    g = gcd(*h)
    h = (h[0]//g,h[1]//g)
    refs.append((r,h,(h[1],-h[0])))
assert len(refs)==6
assert max(abs(c) for _,h,_ in refs for u in G for c in act(u,h)) == 3

# Uniform elimination bound for the two folded-coordinate differences:
# F(y)=sum |alpha(y)| differs from length(6y) by <6. On a line in
# direction alpha^vee, F-|alpha| is even about the alpha=0 wall and
# convex. Thus for a reflection of length change <=5, after optionally
# reflecting the source in the finite alpha-wall, displacement is
# h*alpha^vee with 2|h| < 5+12. Folding this segment into the dominant
# chamber gives coordinate slopes of absolute value <=3 (asserted above).
# Taking integer parts therefore gives |dm|,|dn| <= 26; use 27.
DROPS = (1,3,5)
B = 27
rules = [[[] for _ in range(6)] for i in types]

# Eliminate the affine reflection level k. With fixed finite parts v,rv,
# the translation difference from rP is integral in unscaled coordinates.
# Since the coroot is primitive, it is an integer coroot multiple iff
# its pairing with the perpendicular row mu vanishes.
for i,(u,v) in enumerate(types):
    for r,h,mu in refs:
        vj = ix[mul(r,v)]
        t = row(mu,u)
        for uj,U in enumerate(G):
            j = 12*uj+vj
            s = row(mu,U)
            A,Bb = t[0]-s[0], t[1]-s[1]
            assert A*Bb >= 0
            c0 = dot(s,frac[j])-dot(t,frac[i])
            assert c0%6 == 0
            sg = -1 if min(A,Bb)<0 else 1
            a,b = sg*A,sg*Bb
            for k in DROPS:
                out = rules[i][k]
                for dm in range(-B,B+1):
                    rem = base[i]-base[j]-k-10*dm
                    if rem%6:
                        continue
                    dn = rem//6
                    if abs(dn)>B:
                        continue
                    C = sg*(c0//6 + s[0]*dm+s[1]*dn)
                    lo,lv = max(0,-dm),max(0,-dn)
                    if C < a*lo+b*lv:
                        continue
                    # Exact integer domain a*m+b*n=C is a union of boxes.
                    # Upper endpoint -1 denotes infinity.
                    edge = (j,dm,dn)
                    if a==b==0:
                        if C==0:
                            out.append((*edge,lo,-1,lv,-1))
                    elif b==0:
                        if C%a==0:
                            out.append((*edge,C//a,C//a,lv,-1))
                    elif a==0:
                        if C%b==0:
                            out.append((*edge,lo,-1,C//b,C//b))
                    else:
                        for m in range(lo,(C-b*lv)//a+1):
                            vnum = C-a*m
                            if vnum%b==0:
                                out.append((*edge,m,m,vnum//b,vnum//b))

@cache
def down(p,k):
    i,m,n = p
    return tuple((j,m+dm,n+dn) for j,dm,dn,l,h,b,t in rules[i][k]
                 if l<=m and (h<0 or m<=h) and b<=n and (t<0 or n<=t))

# Independently compare rule endpoints with literal affine reflections.
# For a downward endpoint Q, |alpha(Q/6)| < L(P)+1 for each root, so
# |2k-alpha(P/6)| < L(P)+1 bounds the reflection levels in this check.
for i in range(len(types)):
    p = (i,i%3,(i//3)%3)
    P = point(p)
    assert L(p)==length(P)
    literal = {k:set() for k in DROPS}
    for r,h,mu in refs:
        R = act(r,P)
        aP = max(abs(dot(a,P)) for a in roots)
        limit = (6*(L(p)+1)+aP)//12+1
        for lev in range(-limit,limit+1):
            Q = (R[0]+6*lev*h[0],R[1]+6*lev*h[1])
            k = L(p)-length(Q)
            if k in literal:
                literal[k].add(Q)
    for k in DROPS:
        ds = down(p,k)
        assert len(ds)==len(literal[k]) and {point(q) for q in ds}==literal[k]

# Exact saturation thresholds for the whole depth-h downward graph.
# Beyond a threshold a bounded rule is absent; an unbounded rule is
# active independently of that coordinate and its child is saturated.
# Translation in the folded coordinates preserves vertex identity and
# all mergers. This eliminates the unbounded top coordinates, not N
# values sampled from a prefix.
cap = [[(0,0) for i in types]]
for depth in range(1,6):
    level = []
    for i in range(len(types)):
        M=N=0
        for k in DROPS:
            if k>depth:
                continue
            for j,dm,dn,l,h,b,t in rules[i][k]:
                cm,cn = cap[depth-k][j]
                M = max(M,h+1 if h>=0 else max(l,cm-dm))
                N = max(N,t+1 if t>=0 else max(b,cn-dn))
        level.append((M,N))
    cap.append(level)
print("symbolic rule boxes by drop:", [sum(len(tab[k]) for tab in rules) for k in DROPS])
print("max saturation thresholds by depth:",
      [(max(x for x,y in lev),max(y for x,y in lev)) for lev in cap])
print("disjoint top classes:", sum((m+1)*(n+1) for m,n in cap[5]), flush=True)

counts = Counter()
profiles = Counter()
projection = set()
witness = None
for i,(M,N) in enumerate(cap[5]):
    for m in range(M+1):
        for n in range(N+1):
            w = (i,m,n)
            layers = [{w:[]}] + [{} for _ in range(5)]
            for depth in range(5):
                for p in layers[depth]:
                    for k in DROPS:
                        if depth+k<=5:
                            layer = layers[depth+k]
                            for q in down(p,k):
                                layer.setdefault(q,[]).append(p)
            # All downward neighbors of p contribute exactly L(p).
            # Its upward neighbors below w are exactly its incoming list.
            defect = {p:len(up)-d for d,layer in enumerate(layers)
                      for p,up in layer.items()}
            assert min(defect.values())>=0
            assert not any(defect[p] for layer in layers[:3] for p in layer)
            counts["start classes"] += len(layers[5])
            for x,star in layers[5].items():
                if defect[x]!=0:
                    continue
                counts["zero starts"] += 1
                visible = sum(defect[y]>0 for y in star)
                z = next((z for y in star if y in layers[4]
                          for z in layers[4][y] if z in layers[3] and defect[z]>0),None)
                if z is None:
                    continue
                profiles[visible] += 1
                if visible:
                    continue
                counts["failures"] += 1
                steps = ((10,) if m==M else ()) + ((6,) if n==N else ())
                projection.add((L(w),steps))
                if witness is None:
                    witness = dict(w=affine(w),x=affine(x),z=affine(z),N=L(w),
                                   qx=defect[x],qz=defect[z],
                                   star=[(affine(y),L(y)-L(x),defect[y]) for y in star],
                                   z_up=[(affine(y),L(y)-L(z)) for y in layers[3][z]])
print("class counts:",dict(counts))
print("zero start with positive rank-two-above point, by #positive star neighbors:",
      dict(sorted(profiles.items())))
print("projected N, as (base, nonnegative step generators):",sorted(projection))
print("first witness (translation in simple-root evaluations, row-major finite matrix):",witness)
```
