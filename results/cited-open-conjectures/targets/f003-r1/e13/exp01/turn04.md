```python
# Reconstruct the inner J3 case without character-table files. Start with the
# 9-dimensional Weil module of L2(19) over F4 and search for the extra
# order-three element centralizing a 5-element in the unitary model of 3.J3.
import itertools
import numpy as np

F = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], dtype=np.uint8)
bar = np.array([0,1,3,2], dtype=np.uint8)
eye = lambda n: np.eye(n, dtype=np.uint8)
I = eye(9)

def mul(a,b):
    return np.bitwise_xor.reduce(F[a[:,:,None], b[None,:,:]], axis=1)

def power(a,n):
    r = eye(len(a))
    while n:
        if n & 1:
            r = mul(r,a)
        n //= 2
        if n:
            a = mul(a,a)
    return r

def rr(a):
    a = a.copy()
    row, piv = 0, []
    for j in range(a.shape[1]):
        k = next((i for i in range(row,len(a)) if a[i,j]), None)
        if k is None:
            continue
        a[[row,k]] = a[[k,row]]
        a[row] = F[bar[a[row,j]], a[row]]
        v = a[:,j].copy()
        v[row] = 0
        a ^= F[v[:,None], a[row,None,:]]
        piv.append(j)
        row += 1
        if row == len(a):
            break
    return a,piv

def inv(a):
    n = len(a)
    r,p = rr(np.hstack((a,eye(n))))
    assert p == list(range(n))
    return r[:,n:]

def ker(a):
    r,p = rr(a)
    f = [j for j in range(a.shape[1]) if j not in p]
    b = np.zeros((a.shape[1],len(f)),dtype=np.uint8)
    b[f,:] = eye(len(f))
    b[p,:] = r[:len(p),f]
    return b

# K=F2[z]/Phi_19, omega=sum_{i in <4> mod 19} z^i.
mask = (1<<19)-1
def canon(x):
    return x ^ mask if x >> 18 else x

def shift(x,i):
    i %= 19
    return canon(((x << i) & mask) ^ (x >> (19-i)))

def z(i):
    return canon(1 << (i%19))

orb = [pow(4,i,19) for i in range(9)]
omega = canon(sum(1<<i for i in orb))
coords = np.array([0],dtype=np.int32)
for j in range(9):
    u,v = z(j),shift(omega,j)
    coords = np.concatenate((coords,coords^u,coords^v,coords^u^v))
assert len(np.unique(coords)) == 1<<18
back = np.empty_like(coords)
back[coords] = np.arange(len(coords))
def col(x):
    return [(int(back[x])>>(2*j))&3 for j in range(9)]

U = np.array([col(z(j+1)) for j in range(9)],dtype=np.uint8).T
scols = []
for j in range(9):
    w = 0
    for i in range(9):
        a,b = pow(2,i,19),pow(4,i,19)
        w ^= z(b*j+2*a) ^ z(b*j-2*a)
    scols.append(col(w))
S = np.array(scols,dtype=np.uint8).T
trace = lambda j: int(back[np.bitwise_xor.reduce([z(j*a) for a in orb])])
H = np.array([[trace(j-i) for j in range(9)] for i in range(9)],dtype=np.uint8)
star = lambda g: bar[g].T
for g in (U,S):
    assert np.array_equal(mul(mul(star(g),H),g),H)
assert np.array_equal(power(U,19),I) and np.array_equal(power(S,2),I)

# Confirm the seed group and select an actual element t of order five.
els = [I]
seen = {I.tobytes()}
for g in els:
    for x in (U,S):
        a = mul(g,x)
        if a.tobytes() not in seen:
            seen.add(a.tobytes())
            els.append(a)
            assert len(els)<=3420
assert len(els)==3420
t = next(g for g in els[1:] if np.array_equal(power(g,5),I))
t2 = mul(t,t)
V0 = ker(t^I)
V1 = ker(t2^F[2,t]^I)
V2 = ker(t2^F[3,t]^I)
assert [v.shape[1] for v in (V0,V1,V2)] == [1,4,4]
P = np.column_stack((V0,V1,V2))
Pi = inv(P)
T = mul(mul(Pi,t),P)[1:5,1:5]
D = mul(mul(star(P),H),P)[1:5,5:9]
Di = inv(D)

# V1 is two-dimensional over F16. An extra order-three is determined up to
# inversion by its two distinct F16 eigenlines; V2 is its Hermitian dual.
lines = {}
for v in itertools.product(range(4),repeat=4):
    if any(v):
        v = np.array(v,dtype=np.uint8)[:,None]
        L = rr(np.column_stack((v,mul(T,v))).T)[0].T.copy()
        lines[L.tobytes()] = L
assert len(lines)==17
Gsize = 50232960
scalars = {F[a,I].tobytes() for a in (1,2,3)}
rng = np.random.default_rng(1905)
words = [els[i] for i in rng.integers(1,len(els),size=36)]
surv = []
for L,M in itertools.combinations(lines.values(),2):
    Q = np.column_stack((L,M))
    A = mul(Q,F[np.array([2,2,3,3],dtype=np.uint8)[:,None],inv(Q)])
    B = mul(mul(Di,star(mul(A,A))),D)
    r = I.copy()
    r[1:5,1:5],r[5:9,5:9] = A,B
    r = mul(mul(P,r),Pi)
    assert np.array_equal(mul(r,t),mul(t,r)) and np.array_equal(power(r,3),I)
    assert np.array_equal(mul(mul(star(r),H),r),H)
    if all(power(mul(w,r),Gsize).tobytes() in scalars for w in words):
        surv.append(r)

def rows(g):
    return ["".join(str(int(x)) for x in row) for row in g]
print("Seed order",len(els),"centralizing cyclic extensions tested",136,
      "passing projective order sieve",len(surv))
print("U",rows(U))
print("S",rows(S))
print("t",rows(t))
for i,r in enumerate(surv):
    print("r",i,rows(r))
```
