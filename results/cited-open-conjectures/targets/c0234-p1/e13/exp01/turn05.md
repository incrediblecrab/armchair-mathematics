```python
# Replay the same signed doubling at every odd seed length in the hypothesis.
# F4 digits encode a+b*T as a+2*b, with T^2=T+1.
def check(q, w, h):
    def add(a,b):
        return a ^ b if q == 4 else (a+b) % q
    def neg(a):
        return a if q == 4 else (-a) % q
    def mul(a,b):
        if q != 4:
            return a*b % q
        c = (a if b&1 else 0) ^ (a<<1 if b&2 else 0)
        return c ^ 7 if c&4 else c

    def W(word):
        A,B,C,D = [[0]*(1+len(word)) for _ in range(4)]
        A[0] = D[0] = 1
        for j,a in enumerate(word):
            for dst,src in (((B,A),(D,C)) if not j%2 else ((A,B),(C,D))):
                for i in range(j+1):
                    dst[i+1] = add(dst[i+1],mul(a,src[i]))
        return A,B,C,D

    m = len(w)
    _,B,C,_ = W(w)
    b = B[m]
    assert b and [add(x,mul(h,y)) for x,y in zip(B,C)] == [0]*m+[b]
    c = b
    for _ in range(m//2):
        c = mul(c,h)
    v = []
    for j,a in enumerate(w):
        s = neg(1) if j%2 else 1
        v.extend((s,mul(s,mul(h,a) if j%2 else a)))
    A,_,_,D = W(v)
    assert [add(x,neg(y)) for x,y in zip(A,D)] == [0]*(2*m)+[c]
    word = v+[neg(a) for a in v]
    assert all(word)
    results = []
    for k in (4*m-5,4*m-4):
        L,R = [0]*(k+1),[0]*(k+1)
        left,right = [tuple(L)],[tuple(R)]
        def rhs(l,r,i):
            return mul(r[0],l[i-2]) if i%4 in (2,3) else mul(l[0],r[i-2])
        for j,a in enumerate(word):
            u,f,hist = (L,R,left) if not j%2 else (R,L,right)
            u[0] = add(u[0],a)
            for i in range(2,k+1):
                u[i] = add(rhs(L,R,i),neg(f[i]))
                if not j%2 and i==2:
                    L[1] = L[2]
            hist.append(tuple(u))
        assert not any(L+R)
        n = len(v)
        for i in range(n):
            r = right[i]
            for l in (left[i],left[(i+1)%n]):
                assert l[1]==l[2] and not r[1]
                assert all(add(l[t],r[t]) == rhs(l,r,t) for t in range(2,k+1))
        counts = len(set(left[:-1])), len(set(right[:-1]))
        assert counts == (n,n)
        results.append((k,*counts))
    print("q,m,h,b,trace coefficient:",(q,m,h,b,c),
          "; (k, distinct left, distinct right):",results)

for w in ([2]*3+[3]+[1]*7,
          ([2]+[1]*3)*3+[3],
          [2,1]*7+[3],
          [2,3]+[1]*15,
          [2]*3+[3]+[1]*15):
    check(4,w,1)
check(7,[1,1,1,3,5,3]*3+[1,1,1],5)
```
