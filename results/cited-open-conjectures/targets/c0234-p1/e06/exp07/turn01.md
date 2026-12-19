```python
# F4 digits: 0, 1, a, b=a+1, with a^2=b. Addition is XOR.
a, b = 2, 3
mul = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
inv = (None,1,b,a)

# A polynomial is represented by two bit planes, for coefficients 1 and a.
O, I = (0,0), (1,0)
Id = (I,O,O,I)
def add(P,Q):
    return P[0]^Q[0], P[1]^Q[1]
def X(P):
    return P[0]<<1, P[1]<<1
def scale(c,P):
    u,v = P
    return (O,P,(v,u^v),(u^v,u))[c]
def mono(c,d):
    return scale(c,(1<<d,0))
def transfer(word):
    A,B,C,D = Id
    for z in word:
        A,B,C,D = add(X(A),B),scale(z,A),add(X(C),D),scale(z,C)
    return A,B,C,D
def trace(M):
    return add(M[0],M[3])
def right_T1_inverse(M):
    A,B,C,D = M
    return B,add(A,X(B)),D,add(C,X(D))
def shears(word):
    A,B,C,D = Id
    for i,w in enumerate(word):
        if i%2 == 0:
            B,D = add(B,X(scale(w,A))),add(D,X(scale(w,C)))
        else:
            A,C = add(A,X(scale(w,B))),add(C,X(scale(w,D)))
    return A,B,C,D

# Symbolic base identities for the uniform seed proof.
# T(z)=[[X,z],[1,0]], P=T(1), S=T(b) P T(a).
S = transfer([b,1,a])
SPinv = right_T1_inverse(S)
Q = right_T1_inverse(SPinv)
assert trace(Q) == O and trace(SPinv) == mono(1,2)
print("tr(S P^-2)=0; tr(S P^-1)=X^2")

def replay(word,k):
    l,r = bytearray(k+1),bytearray(k+1)
    seen = (set(),set())
    for i,u in enumerate(word):
        side = i%2
        v,other = (l,r) if side == 0 else (r,l)
        v[0] ^= u
        ml,mr = mul[l[0]],mul[r[0]]
        for d in range(2,k+1):
            rhs = mr[l[d-2]] if d%4 >= 2 else ml[r[d-2]]
            v[d] = rhs ^ other[d]
            if d == 2 and side == 0:
                l[1] = l[2]
        assert l[1] == l[2] and r[1] == 0
        assert all((l[d]^r[d]) == (mr[l[d-2]] if d%4 >= 2 else ml[r[d-2]])
                   for d in range(2,k+1)), (i,k)
        seen[side].add(bytes(v))
    return (sum(x != 0 for x in l),sum(x != 0 for x in r),
            len(seen[0]),len(seen[1]),
            len({v[:-1] for v in seen[0]}),len({v[:-1] for v in seen[1]}))

print("j m n k | h prod(w) | endpoint nonzeros L,R | distinct L,R at k and k-1")
for j in range(1,9):
    m = (1<<j)+1
    t = [b,b]+[a]*(m-2)
    seed = [mul[v][1^t[(i+1)%m]] for i,v in enumerate(t)]
    assert seed == [1,a]+[1]*(m-3)+[b]
    assert trace(transfer(seed)) == mono(1,m)
    Z = [z for v in t for z in (1^v,v,1)]
    n,k = len(Z),6*m-4
    assert trace(transfer(Z)) == mono(1,n)
    w = [1]
    for z in Z[:-1]:
        w.append(inv[mul[z][w[-1]]])
    h = mul[Z[-1]][w[-1]]
    prod = 1
    for u in w:
        prod = mul[prod][u]
    A,B,C,D = shears(w)
    assert (h,prod) == (a,b)
    assert add(B,scale(h,C)) == mono(b,n)
    tail = [mul[inv[h] if i%2 == 0 else h][u] for i,u in enumerate(w)]
    word = w+tail
    assert all(word)
    M = shears(word)
    assert all((bits & ((1<<n)-1)) == 0
               for E,F in zip(M,Id) for bits in add(E,F))
    result = replay(word,k)
    print(j,m,n,k,"|",h,prod,"|",*result[:2],"|",*result[2:])
    assert result == (0,0,n,n,n,n)
    if j == 6:
        print("j=6 half:", ''.join(map(str,w)))
```
