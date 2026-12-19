```python
import numpy as np
from time import monotonic

def field(q):
    def add(a, b):
        if q == 8:
            return a ^ b
        return (a % 3 + b % 3) % 3 + 3 * ((a // 3 + b // 3) % 3)

    def mul(a, b):
        if q == 9:  # alpha^2 = -1; code a0 + 3*a1
            x, y, z, t = a % 3, a // 3, b % 3, b // 3
            return (x*z-y*t) % 3 + 3*((x*t+y*z) % 3)
        r = 0  # alpha^3 = alpha + 1; binary polynomial encoding
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a <<= 1
            if a & 8:
                a ^= 0b1011
        return r

    S, M = (np.array([[op(a,b) for b in range(q)] for a in range(q)],
                     dtype=np.uint8) for op in (add, mul))
    N = np.array([next(b for b in range(q) if S[a,b] == 0) for a in range(q)])
    I = np.array([0] + [next(b for b in range(1,q) if M[a,b] == 1)
                        for a in range(1,q)])
    return S, M, N, I

def replay(word, k, S, M, N):
    l, r = [0]*(k+1), [0]*(k+1)
    vertices = []
    for j, u in enumerate(word):
        assert u != 0
        left = j % 2 == 0
        x, y = (l, r) if left else (r, l)
        vertices.append((j % 2, tuple(x)))
        x[0] = int(S[x[0],u])
        for i in range(2,k+1):
            rhs = M[r[0],l[i-2]] if i % 4 >= 2 else M[l[0],r[i-2]]
            x[i] = int(S[rhs,N[y[i]]])
            if left and i == 2:
                l[1] = l[2]
    assert not any(l) and not any(r)
    for j, (_, x) in enumerate(vertices):
        y = vertices[(j+1) % len(word)][1]
        a, b = (x,y) if j % 2 == 0 else (y,x)
        assert a[1] == a[2] and b[1] == 0
        for i in range(2,k+1):
            rhs = M[b[0],a[i-2]] if i % 4 >= 2 else M[a[0],b[i-2]]
            assert S[a[i],b[i]] == rhs
    assert len(set(vertices)) == len(word)
    return (k, len(set(vertices)), "zero edge")

def census(q):
    start = monotonic()
    m, n = 5, 11
    S, M, N, I = field(q)
    def digits(d):
        return ((np.arange(q**d)[:,None] // (q**np.arange(d))) % q).astype(np.uint8)

    # Exact orbit reduction. With C/X=c, lc(c)=d, scale U digits by t/beta
    # and V digits by beta. Then c'(Y)=beta*c(tY), b'=(t/beta)*t^m*b,
    # h'=(t/beta^2)*h. Exactly t=h*d/b, beta=1/(d*t^(m-1))
    # gives c' monic and b'=h'=g. Each orbit has (q-1)^2 members.
    f = digits(m-1)
    f = np.column_stack((f, np.ones(len(f), dtype=np.uint8)))
    H = np.zeros((len(f),2*m+1), dtype=np.uint8)
    H[:,m+1:] = f
    for i in range(m):
        for j in range(m):
            h = i+j+1
            H[:,h] = S[H[:,h], N[M[f[:,i],f[:,j]]]]
    assert np.all(H[:,-1] == 1)  # 1+BC = 1+g*H, H=Y*f*(Y^m-f)

    # Enumerate ordered degree-(5,5) factorizations directly. For monic P,
    # P | 1+gH iff H mod P is a nonzero scalar r, with g=-1/r.
    # A=P/P(0) then runs once through every admissible first factor.
    P = digits(m)
    P = P[P[:,0] != 0]
    width = 3 if q == 8 else 6
    enc = np.arange(q, dtype=np.uint32)
    if q == 9:
        enc = enc % 3 + ((enc // 3) << 3)
    shifts = np.arange(m, dtype=np.uint32)*width
    def pack(v):
        return np.bitwise_or.reduce(enc[v] << shifts, axis=-1)
    dec = np.zeros(1 << width, dtype=np.intp)
    dec[enc] = np.arange(q)
    ones = np.uint32(sum(1 << j for j in range(0,width*m,3)))
    def padd(a,b):
        if q == 8:
            return a ^ b
        s = a+b
        carry = ((s+ones) >> 2) & ones
        return s-3*carry

    target = pack(N[H[:,:m]]) >> width
    J = H.astype(np.intp)
    j1 = J[:,5] + q*J[:,6]
    j2 = J[:,7] + q*J[:,8] + q*q*J[:,9]
    d2, d3 = digits(2).T, digits(3).T
    elements = np.arange(q)[None,:,None]
    matches = []
    for offset in range(0,len(P),32):
        p = P[offset:offset+32]
        v = N[p]  # Y^5 mod P
        powers = []
        for j in range(6):
            powers.append(pack(M[v[:,None,:],elements]))
            shifted = np.zeros_like(v)
            shifted[:,1:] = v[:,:-1]
            v = S[shifted, N[M[v[:,-1,None],p]]]
        a = padd(padd(powers[0][:,d2[0]], powers[1][:,d2[1]]), powers[5][:,1,None])
        b = padd(padd(powers[2][:,d3[0]], powers[3][:,d3[1]]), powers[4][:,d3[2]])
        remhi = padd(a[:,j1], b[:,j2])
        const = remhi & ((1 << width)-1)
        pi, fi = np.nonzero(((remhi >> width) == target) & (const != 0))
        if len(fi):
            g = N[I[dec[const[pi,fi]]]]
            matches.append(np.column_stack((pi+offset,fi,g)))
    triples = np.concatenate(matches) if matches else np.empty((0,3), dtype=np.intp)
    pi, fi, g = triples.T
    z = len(g)
    one = np.ones(z,dtype=np.uint8)
    zero = np.zeros(z,dtype=np.uint8)
    A = M[np.column_stack((P[pi],one)), I[P[pi,0],None]]
    F = M[g[:,None], H[fi]]
    F[:,0] = 1
    D = np.zeros_like(A)
    D[:,0] = 1
    for i in range(1,m+1):
        v = F[:,i]
        for j in range(1,i+1):
            v = S[v,N[M[A[:,j],D[:,i-j]]]]
        D[:,i] = v
    for i in range(2*m+1):
        v = zero
        for j in range(max(0,i-m),min(i,m)+1):
            v = S[v,M[A[:,j],D[:,i-j]]]
        assert np.array_equal(v,F[:,i])

    C = np.column_stack((f[fi],zero))  # C and B store entries divided by X
    B = np.column_stack((N[M[g[:,None],f[fi]]],g)).astype(np.uint8)
    good = np.ones(z,dtype=bool)
    word = np.zeros((z,n),dtype=np.uint8)
    for j in range(n,0,-1):
        e = j//2
        num, den = (B[:,e],A[:,e]) if j%2 else (A[:,e],B[:,e-1])
        good &= (num != 0) & (den != 0)
        u = M[num,I[den]]
        word[:,j-1] = u
        v = N[u,None]
        if j%2:
            B = S[B,M[v,A]]
            D[:,1:] = S[D[:,1:],M[v,C[:,:-1]]]
        else:
            A[:,1:] = S[A[:,1:],M[v,B[:,:-1]]]
            C = S[C,M[v,D]]
    good &= (A[:,0] == 1) & (D[:,0] == 1)
    good &= ~np.any(A[:,1:] | D[:,1:] | B | C, axis=1)
    hits = np.flatnonzero(good)
    orbit = (q-1)**2
    print("q,n =",q,n,"normalized (c,g), ordered splits, legal W =",
          len(f)*(q-1),z,len(hits),"; unnormalized =",
          tuple(orbit*t for t in (len(f)*(q-1),z,len(hits))), flush=True)
    if len(hits):
        t = hits[0]
        w, h = word[t], int(g[t])
        tail = [int(M[u,I[h] if j%2 == 0 else h]) for j,u in enumerate(w)]
        full = w.tolist()+tail
        print("f ascending =",f[fi[t]].tolist(),"b=h =",h,
              "monic P ascending =",P[pi[t]].tolist()+[1], flush=True)
        print("increments =",full,"replay =",
              [replay(full,k,S,M,N) for k in (18,17)], flush=True)
    print("seconds =",round(monotonic()-start,2),flush=True)

for q in (8,9):
    census(q)
```
