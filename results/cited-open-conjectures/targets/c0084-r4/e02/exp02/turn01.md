```python
from collections import Counter

L = 24
E = (1, 0, 0, 1, 0, 0)
S = [(-1, 0, 0, 1, 1, 0), (0, 1, 1, 0, 0, 0), (1, 0, 0, -1, 0, 0)]

def mul(f, g):
    a,b,c,d,u,v = f
    A,B,C,D,U,V = g
    return (a*A+b*C, a*B+b*D, c*A+d*C, c*B+d*D, a*U+b*V+u, c*U+d*V+v)

def inv(f):
    a,b,c,d,u,v = f
    return (a,c,b,d,-a*u-c*v,-b*u-d*v)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

F, words, idx = [E], [()], {E:0}
for i,f in enumerate(F):
    if len(words[i]) < L:
        for s in range(3):
            g = mul(f,S[s])
            if g not in idx:
                idx[g] = len(F)
                F.append(g)
                words.append(words[i]+(s,))
n = len(F)
ell = list(map(len,words))
R = [[idx.get(mul(f,s),-1) for s in S] for f in F]
def ev(word):
    i = 0
    for s in word:
        i = R[i][s]
        assert i >= 0
    return i
def name(i):
    return ''.join(map(str,words[i])) or 'e'

I, above, up, down = [0]*n, [0]*n, [0]*n, [0]*n
I[0] = 1
for i in range(n):
    word = words[i]
    if word:
        s = word[-1]
        m = I[R[i][s]]
        I[i] = m
        for j in bits(m):
            k = R[j][s]
            assert k >= 0
            I[i] |= 1 << k
    for j in bits(I[i]):
        above[j] |= 1 << i
    for k in range(len(word)):
        j = ev(word[:k]+word[k+1:])
        assert ell[j] < ell[i] and I[i] & (1 << j)
        down[i] |= 1 << j
        up[j] |= 1 << i
    assert down[i].bit_count() == ell[i]

M = [i for i in range(n) if all(R[i][s]>=0 and ell[R[i][s]]<ell[i] for s in (0,2))]
MM = sum(1 << i for i in M)
def point(i):
    a,b,c,d,u,v = F[i]
    return (a+2*u,c+2*v)  # 2*iP
def mirror(p,q):
    a,b = p
    c,d = q
    assert p != q
    if b == d and (a+c)%2 == 0:
        return (-1,0,0,1,(a+c)//2,0)
    if a == c and (b+d)%2 == 0:
        return (1,0,0,-1,0,(b+d)//2)
    if c-a == b-d and (c-b)%2 == 0:
        k = (c-b)//2
        return (0,1,1,0,k,-k)
    if c-a == d-b and (c+b)%2 == 0:
        k = (c+b)//2
        return (0,-1,-1,0,k,k)
    return None

def kind(g):
    a,b,c,d,u,v = g
    if a*d-b*c == -1:
        sq = mul(g,g)
        assert sq[:4] == E[:4]
        return 'reflection' if sq == E else 'glide'
    return {(1,1):'translation',(-1,-1):'half-turn',(0,0):'quarter-turn'}[a,d]

# For each maximal x, bit masks of larger comparable maximal lifts on
# Coxeter-mirror images, classified by the actual displacement z*x^-1.
classes = {x:{} for x in M}
for x in M:
    for z in bits(above[x] & MM & ~(1<<x)):
        r = mirror(point(x),point(z))
        g = mul(F[z],inv(F[x]))
        k = kind(g)
        assert (k == 'reflection') == bool(up[x] & (1<<z))
        if r is not None:
            assert point(idx[mul(r,F[x])]) == point(z)
            if k == 'reflection':
                assert r == g
            classes[x][k] = classes[x].get(k,0) | (1<<z)
        else:
            assert k != 'reflection'

def degree(w,x):
    return ell[x] + (up[x] & I[w]).bit_count()

h, h1h = ev((0,2)), ev((0,2,1,0,2))
calg = mul(F[h1h],inv(F[h]))
assert degree(h1h,h) == 6 and mul(calg,calg) == E[:4]+(1,-1)
print("Calibration x,w,d_w(x),g^2:",name(h),name(h1h),degree(h1h,h),mul(calg,calg))

stats, class_zero, class_all, layer = Counter(), Counter(), Counter(), Counter()
samples = {}
def save(tag,w,x,z):
    if tag not in samples:
        samples[tag] = (w,x,z)

for w in M:
    deg = {v:degree(w,v) for v in bits(I[w])}
    assert min(deg.values()) == ell[w]
    pos = sum(1 << v for v,d in deg.items() if d > ell[w])
    for x in bits(I[w] & MM):
        stats['comparable pairs'] += 1
        active = {k:m & pos for k,m in classes[x].items()}
        for k,m in active.items():
            class_all[k] += m.bit_count()
        glide = active.get('glide',0)
        if glide:
            save('positive glide, unrestricted x',w,x,next(bits(glide)))
        if deg[x] != ell[w]:
            continue
        stats['zero x'] += 1
        witness = above[x] & pos
        if not witness:
            continue
        stats['zero x, positive somewhere'] += 1
        layer[ell[w]] += 1
        assert witness & MM
        eligible = up[x] & MM & pos
        assert eligible == active.get('reflection',0)
        for k,m in active.items():
            class_zero[k] += m.bit_count()
        if eligible:
            stats['zero x, positive eligible'] += 1
            save('lookup exercised',w,x,next(bits(eligible)))
        else:
            stats['counterexample'] += 1
            save('counterexample',w,x,next(bits(glide or (witness & MM))))
        if glide:
            stats['zero x, positive glide'] += 1
            save('zero x with positive glide',w,x,next(bits(glide)))
            if not eligible:
                save('glide counterexample',w,x,next(bits(glide)))
        if any(m for k,m in active.items() if k != 'reflection'):
            stats['zero x, some lost positive quotient neighbor'] += 1

print("Affine maps, maximal tops, length bound:",n,len(M),L)
print("Pair counts:",dict(stats),"counterexamples:",stats['counterexample'])
print("Positive quotient-neighbor triples by lift displacement, all x:",dict(class_all))
print("Same triples restricted to zero x:",dict(class_zero))
print("Zero x with positive above, by top length:",sorted(layer.items()))

def embed(lo,hi):
    cur, keep = lo,[]
    for j in reversed(range(ell[hi])):
        s = words[hi][j]
        k = R[cur][s]
        if k >= 0 and ell[k] < ell[cur]:
            keep.append(j+1)
            cur = k
    assert cur == 0
    return keep[::-1]

for tag,(w,x,z) in samples.items():
    g = mul(F[z],inv(F[x]))
    print("\n",tag)
    print("x,w,z:",name(x),name(w),name(z),"lengths:",(ell[x],ell[w],ell[z]),
          "degrees x,z:",(degree(w,x),degree(w,z)))
    print("Subword positions (1-based), x in z, z in w:",embed(x,z),embed(z,w))
    print("2*xP,2*zP,mirror:",point(x),point(z),mirror(point(x),point(z)))
    print("g,kind,g^2:",g,kind(g),mul(g,g))
    print("All eligible upward neighbors (word,ambient degree):",
          [(name(v),degree(w,v)) for v in bits(up[x] & I[w] & MM)])
    if 'counterexample' in tag:
        for v in (x,z):
            print("Ambient upward neighbors of",name(v),[name(y) for y in bits(up[v] & I[w])])
```
