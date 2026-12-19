```python
# F4 digits: 0,1,2,3 = 0,1,t,t^2, where t^2=t+1.
mul = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
Z, O = (0,0), (1,0)
I = (O,Z,Z,O)

# A polynomial is two integer bit planes; bit j encodes [X^j].
def add(p,q):
    return p[0]^q[0], p[1]^q[1]

def dx(p,d):
    x,y = p
    a,b = (Z,(x,y),(y,x^y),(x^y,x))[d]
    return a<<1, b<<1

def mon(d,j):
    return (d&1)<<j, (d>>1)<<j

def terms(p):
    return [(j, ((p[0]>>j)&1) + 2*((p[1]>>j)&1))
            for j in range(max(x.bit_length() for x in p))
            if ((p[0]|p[1])>>j)&1]

def product(word):
    A,B,C,D = I
    for d in word:
        A,B,C,D = add(dx(A,d),B), A, add(dx(C,d),D), C
    return A,B,C,D

u = (1,3,3,1,2)
def block(d):
    return (d,) + u + (1,) + u[::-1]

P0 = product(block(0))
print("P0 row-major, as (degree,digit) lists:", [terms(p) for p in P0])
assert P0[2] == mon(2,11) and product(block(0)*2) == I

# Verify P_d Q = Q S(d)|_{X -> tX^12} column by column,
# where Q=(e1,P0 e1). No inversion or truncation is used.
for d in range(4):
    A,B,C,D = product(block(d))
    E,F,G,H = product(block(d)+block(0))
    assert (A,C) == (add(P0[0],mon(mul[d][2],12)), P0[2])
    assert (E,G) == (O,Z)
print("common-basis identities verified for all four d")

# Explicit marked seed, with a=t: 127 ones followed by a,a,a,1+a.
seed = (1,)*127 + (2,2,2,3)
word = tuple(c for d in seed for c in block(d))
for w,coeff in ((seed,3),(word,2)):
    A,B,C,D = product(w)
    tr = add(A,D)
    print("length",len(w),"untruncated trace",terms(tr))
    assert tr == mon(coeff,len(w))

n = len(word)
mask = (1<<n)-1
square = product(word*2)
reduced = tuple((x&mask,y&mask) for x,y in square)
print("square modulo X^%d:" % n, [terms(p) for p in reduced])
assert reduced == I

# Independent replay: change one endpoint color, keep the other endpoint
# fixed, and solve (1) in increasing coordinate order.
k = 2*n-4
l,r = bytearray(k+1),bytearray(k+1)
seen = [set(),set()]
for j,d in enumerate(word*2):
    side = j%2
    v = (l,r)[side]
    v[0] ^= d
    mx,my = mul[l[0]],mul[r[0]]
    if side == 0:
        l[1] = r[2] ^ my[l[0]]  # l1=l2, needed already at i=3
        for i in range(2,k+1):
            l[i] = r[i] ^ (my[l[i-2]] if i&2 else mx[r[i-2]])
    else:
        for i in range(2,k+1):
            r[i] = l[i] ^ (my[l[i-2]] if i&2 else mx[r[i-2]])
    assert l[1] == l[2] and r[1] == 0
    assert all(l[i]^r[i] == (my[l[i-2]] if i%4 in (2,3) else mx[r[i-2]])
               for i in range(2,k+1))
    seen[side].add(bytes(v))

print("k, moves, distinct left/right, final nonzero coordinate counts:",
      k, 2*n, [len(s) for s in seen], [sum(x!=0 for x in v) for v in (l,r)])
assert not any(l) and not any(r) and all(len(s)==n for s in seen)
```
