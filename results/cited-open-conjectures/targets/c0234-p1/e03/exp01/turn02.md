```python
import numpy as np
from time import monotonic

def field(q):
    def add(a,b):
        if q == 8:
            return a ^ b
        return (a%3+b%3)%3 + 3*((a//3+b//3)%3)
    def mul(a,b):
        if q == 9:
            x,y,z,t = a%3,a//3,b%3,b//3
            return (x*z-y*t)%3 + 3*((x*t+y*z)%3)
        r = 0
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a <<= 1
            if a & 8:
                a ^= 0b1011
        return r
    S,M = (np.array([[op(a,b) for b in range(q)] for a in range(q)],
                    dtype=np.uint8) for op in (add,mul))
    N = np.array([next(b for b in range(q) if S[a,b]==0) for a in range(q)])
    I = np.array([0]+[next(b for b in range(1,q) if M[a,b]==1)
                      for a in range(1,q)])
    return S,M,N,I

def replay(word,k,S,M,N):
    l,r = [0]*(k+1),[0]*(k+1)
    vertices = []
    for j,u in enumerate(word):
        assert u != 0
        x,y = (l,r) if j%2==0 else (r,l)
        vertices.append((j%2,tuple(x)))
        x[0] = int(S[x[0],u])
        for i in range(2,k+1):
            rhs = M[r[0],l[i-2]] if i%4 >= 2 else M[l[0],r[i-2]]
            x[i] = int(S[rhs,N[y[i]]])
            if j%2==0 and i==2:
                l[1] = l[2]
    assert not any(l) and not any(r)
    for j,(_,x) in enumerate(vertices):
        y = vertices[(j+1)%len(word)][1]
        a,b = (x,y) if j%2==0 else (y,x)
        assert a[1]==a[2] and b[1]==0
        assert all(S[a[i],b[i]] == (M[b[0],a[i-2]] if i%4>=2 else M[a[0],b[i-2]])
                   for i in range(2,k+1))
    assert len(set(vertices))==len(word)
    return (k,len(set(vertices)),"zero edge")

def census(q):
    start = monotonic()
    m,n = 5,11
    S,M,N,I = field(q)
    def digits(d):
        return ((np.arange(q**d)[:,None]//(q**np.arange(d)))%q).astype(np.uint8)

    # Scale the U and V increments by t/beta and beta, respectively.
    # For d=lc(c), t=hd/b and beta=1/(d*t^(m-1)) uniquely normalize
    # c to a monic f and b=h to a single nonzero scalar g.
    f = digits(m-1)
    f = np.column_stack((f,np.ones(len(f),dtype=np.uint8)))
    H = np.zeros((len(f),2*m+1),dtype=np.uint8)
    H[:,m+1:] = f
    for i in range(m):
        for j in range(m):
            s = i+j+1
            H[:,s] = S[H[:,s],N[M[f[:,i],f[:,j]]]]
    assert np.all(H[:,-1]==1) and np.all(H[:,0]==0)

    # For each monic degree-five P with P(0)!=0, find all f for which
    # H=Y*f*(Y^5-f) is a nonzero constant modulo P. Then g=-1/(H mod P).
    P = digits(m)
    P = P[P[:,0]!=0]
    width = 3 if q==8 else 6
    enc = np.arange(q,dtype=np.uint32)
    if q==9:
        enc = enc%3 + ((enc//3)<<3)
    shifts = np.arange(m,dtype=np.uint32)*width
    def pack(v):
        return np.bitwise_or.reduce(enc[v]<<shifts,axis=-1)
    dec = np.zeros(1<<width,dtype=np.intp)
    dec[enc] = np.arange(q)
    ones = np.uint32(sum(1<<j for j in range(0,width*m,3)))
    def padd(a,b):
        if q==8:
            return a^b
        s = a+b
        return s-3*(((s+ones)>>2)&ones)

    target = pack(N[H[:,:m]])>>width
    J = H.astype(np.intp)
    j1,j2 = J[:,5]+q*J[:,6],J[:,7]+q*J[:,8]+q*q*J[:,9]
    d2,d3 = digits(2).T,digits(3).T
    elements = np.arange(q)[None,:,None]
    matches = []
    for offset in range(0,len(P),32):
        p = P[offset:offset+32]
        v = N[p]
        powers = []
        for j in range(6):
            powers.append(pack(M[v[:,None,:],elements]))
            shifted = np.zeros_like(v)
            shifted[:,1:] = v[:,:-1]
            v = S[shifted,N[M[v[:,-1,None],p]]]
        a = padd(padd(powers[0][:,d2[0]],powers[1][:,d2[1]]),powers[5][:,1,None])
        b = padd(padd(powers[2][:,d3[0]],powers[3][:,d3[1]]),powers[4][:,d3[2]])
        rem = padd(a[:,j1],b[:,j2])
        const = rem&((1<<width)-1)
        pi,fi = np.nonzero(((rem>>width)==target)&(const!=0))
        if len(fi):
            g = N[I[dec[const[pi,fi]]]]
            matches.append(np.column_stack((pi+offset,fi,g)))

    triples = np.concatenate(matches) if matches else np.empty((0,3),dtype=np.intp)
    pi,fi,g = triples.T
    z = len(g)
    one,zero = np.ones(z,dtype=np.uint8),np.zeros(z,dtype=np.uint8)
    A = M[np.column_stack((P[pi],one)),I[P[pi,0],None]]
    F = M[g[:,None],H[fi]]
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

    C = np.column_stack((f[fi],zero))
    B = np.column_stack((N[M[g[:,None],f[fi]]],g)).astype(np.uint8)
    initial = tuple(x.copy() for x in (A,B,C,D))
    good = np.ones(z,dtype=bool)
    word = np.zeros((z,n),dtype=np.uint8)
    for j in range(n,0,-1):
        e = j//2
        num,den = (B[:,e],A[:,e]) if j%2 else (A[:,e],B[:,e-1])
        good &= (num!=0)&(den!=0)
        u = M[num,I[den]]
        word[:,j-1] = u
        v = N[u,None]
        if j%2:
            B = S[B,M[v,A]]
            D[:,1:] = S[D[:,1:],M[v,C[:,:-1]]]
        else:
            A[:,1:] = S[A[:,1:],M[v,B[:,:-1]]]
            C = S[C,M[v,D]]
    good &= (A[:,0]==1)&(D[:,0]==1)
    for x in (A[:,1:],D[:,1:],B,C):
        good &= ~np.any(x,axis=1)
    hits = np.flatnonzero(good)
    counts = (len(f)*(q-1),z,len(hits))
    print("q,n =",q,n,"normalized parameter sets, ordered splits, legal W =",counts,
          "unnormalized =",tuple((q-1)**2*c for c in counts),flush=True)
    print("normalized legal W by g=1,...,q-1:",np.bincount(g[hits],minlength=q)[1:].tolist())
    if len(hits):
        t = next((t for t in hits if g[t]!=1),hits[0])
        w,h = word[t],int(g[t])
        tail = [int(M[u,I[h] if j%2==0 else h]) for j,u in enumerate(w)]
        full = w.tolist()+tail
        print("h =",h,"A,B/X,C/X,D ascending in Y =", [x[t].tolist() for x in initial])
        print("increments =",full,"replay =", [replay(full,k,S,M,N) for k in (18,17)])
    print("seconds =",round(monotonic()-start,2),flush=True)

for q in (8,9):
    census(q)
```
