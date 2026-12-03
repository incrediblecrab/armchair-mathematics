```python
import itertools
import numpy as np

def field(m):
    q = 3**m
    modulus = [1,0,1] if m == 2 else [2,2,0,1]  # t^2+1 or t^3-t-1
    ds = [[(i//3**j)%3 for j in range(m)] for i in range(q)]
    def enc(a):
        return sum((v%3)*3**j for j,v in enumerate(a))
    add = np.empty((q,q), dtype=np.uint8)
    mul = np.empty_like(add)
    for i,a in enumerate(ds):
        for j,b in enumerate(ds):
            add[i,j] = enc([x+y for x,y in zip(a,b)])
            h = [0]*(2*m-1)
            for s,x in enumerate(a):
                for t,y in enumerate(b):
                    h[s+t] += x*y
            for s in range(len(h)-1,m-1,-1):
                for t in range(m):
                    h[s-m+t] -= h[s]*modulus[t]
            mul[i,j] = enc(h[:m])
    neg = np.array([enc([-x for x in a]) for a in ds], dtype=np.uint8)
    inv = np.zeros(q, dtype=np.uint8)
    for i in range(1,q):
        inv[i] = np.flatnonzero(mul[i] == 1).item()
    return add,mul,neg,inv

def verify(c,F):
    add,mul,neg,inv = F
    n = len(c)
    k = 2*n-4
    w = [1]
    for e in c[:-1]:
        w.append(inv[mul[e,w[-1]]])
    if n%2:
        h = inv[mul[c[-1],w[-1]]]
        tail = [mul[v,h if j%2 == 0 else inv[h]] for j,v in enumerate(w)]
    else:
        assert mul[c[-1],w[-1]] == neg[1]
        tail = [neg[v] for v in w]
    l,r = [0]*(k+1),[0]*(k+1)
    left,right = [],[]
    for j,v in enumerate(w+tail):
        side,other,seen = (r,l,right) if j%2 else (l,r,left)
        assert v
        side[0] = add[side[0],v]
        for i in range(2,k+1):
            t = mul[r[0],l[i-2]] if i%4 >= 2 else mul[l[0],r[i-2]]
            side[i] = add[t,neg[other[i]]]
            if i == 2:
                l[1] = l[2]
        assert l[1] == l[2] and r[1] == 0
        assert all(add[l[i],r[i]] == (mul[r[0],l[i-2]] if i%4 >= 2 else mul[l[0],r[i-2]])
                   for i in range(2,k+1))
        seen.append(tuple(side))
    assert not any(l+r)
    for dim in (k,k-1):
        assert all(len({v[:dim+1] for v in seen}) == n for seen in (left,right))

def complete(p,F):
    # Polynomials in matching size, i.e. coefficient j corresponds to z^(n-2j).
    add,mul,neg,inv = F
    s,L = p.shape
    d = (s+3)//2
    one = np.zeros((d+1,L),dtype=np.uint8)
    one[0] = 1
    def path_pair(edges):
        prev,cur = one,one
        for e in edges:
            nxt = cur.copy()
            nxt[1:] = add[cur[1:],mul[e,prev[:-1]]]
            prev,cur = cur,nxt
        return prev,cur
    P0,P = path_pair(p)
    R0,R = path_pair(p[1:])
    # A=P+t*R, B=t*P0+t^2*R0, C=t*P; residual A+xB+yC.
    A = add[P[1:],R[:-1]]
    B = P0[:-1].copy()
    B[1:] = add[B[1:],R0[:-2]]
    C = P[:-1]
    S = neg[A[0]]                        # x+y=S
    H = add[A,mul[C,S]]
    D = add[B,neg[C]]
    pivot = np.argmax(D != 0,axis=0)
    idx = np.arange(L)
    u = D[pivot,idx]
    x = mul[neg[H[pivot,idx]],inv[u]]
    y = add[S,neg[x]]
    ok = (u != 0) & (x != 0) & (y != 0) & ~np.any(add[H,mul[D,x]],axis=0)
    for j in np.flatnonzero(ok):
        yield tuple(map(int,p[:,j]))+(int(x[j]),int(y[j]),1)
    for j in np.flatnonzero((u == 0) & ~np.any(H,axis=0)):
        for a in range(1,len(inv)):
            b = int(add[S[j],neg[a]])
            if b:
                yield tuple(map(int,p[:,j]))+(a,b,1)

def trial(q,n,F,cap):
    base = q-1
    s = n-3
    total = base**s
    batch = 2048
    rng = np.random.default_rng(20261203+100*q+n)
    hits = 0
    first = None
    used = 0
    for start in range(0,min(total,cap),batch):
        L = min(batch,total-start,cap-start)
        if total <= cap or start < 8192:
            ids = np.arange(start,start+L,dtype=np.int64)
            p = np.array([1+(ids//base**j)%base for j in reversed(range(s))],dtype=np.uint8)
        else:
            p = rng.integers(1,q,(s,L),dtype=np.uint8)
        for word in complete(p,F):
            verify(word,F)
            hits += 1
            if first is None:
                first = word
        used += L
        if hits and total > cap:
            break
    print("q,n",q,n,"prefix trials",used,"exhaustive",used==total,
          "verified hits",hits,"first",first,flush=True)
    return first

fields = {9:field(2),27:field(3)}
early = {}
# n=4,12 both fields; n=8 over F9; n=13 over F27 follow from
# 2n | 4(q-1)*3^a. n=7 both fields is already certified in the log.
for n,qs in [(5,(9,27)),(8,(27,)),(11,(9,27)),(13,(9,))]:
    for q in qs:
        early[q,n] = trial(q,n,fields[q],500_000)
for q in (9,27):
    if early[q,5]:
        c = early[q,5]*3
        verify(c,fields[q])
        print("q,n",q,15,"verified repeated word",c,flush=True)
```
