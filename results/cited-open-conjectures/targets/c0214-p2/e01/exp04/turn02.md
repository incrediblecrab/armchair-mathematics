```python
from math import comb, factorial, lcm
from fractions import Fraction
from itertools import combinations, product
from functools import cache

def paths(L, Ms):
    r, s = len(L), len(Ms[0])
    q = r-s
    assert q > 0 and q % 2 == 0
    N = {M:sum(L)-sum(M) for M in Ms}
    V = {M:[] for M in Ms}
    fixed = {(i,x) for M in Ms for i,x in enumerate(M)}
    J = list(combinations(range(r),s))
    masks = [(1<<r)-1-sum(1<<j for j in js) for js in J]
    signs = [(-1)**(sum(js)-s*(s-1)//2) for js in J]
    A = [[0]*r for _ in L]
    pref = [0]*r
    for k in range(max(N.values())+q):
        t = k-q+1
        if t >= 0:
            @cache
            def pf(h):
                if not h:
                    return 1
                b = h & -h
                i = b.bit_length()-1
                rem = avail = h ^ b
                ans,sg = 0,1
                while avail:
                    b = avail & -avail
                    v = A[i][b.bit_length()-1]
                    if v:
                        ans += sg*v*pf(rem^b)
                    sg = -sg
                    avail ^= b
                return ans
            W = [sg*pf(h) for sg,h in zip(signs,masks)]
            pf.cache_clear()
            F = {(i,x):[comb(y-x+t+j-i-1,y-x)
                        if y>=x and t+j-i-1>=0 else 0
                        for j,y in enumerate(L)] for i,x in fixed}
            for M in Ms:
                if t > N[M]:
                    continue
                f = F[0,M[0]]
                if s == 1:
                    n = sum(a*b for a,b in zip(W,f))
                else:
                    g = F[1,M[1]]
                    n = sum(w*(f[u]*g[v]-f[v]*g[u]) for (u,v),w in zip(J,W))
                V[M].append(n)
        row = [comb(y-1+k+j+1-r,y-1) if k+j+1>=r else 0
               for j,y in enumerate(L)]
        for i,j in combinations(range(r),2):
            A[i][j] += row[i]*pref[j]-pref[i]*row[j]
        pref = [v+w for v,w in zip(pref,row)]
    return V

def ideal_counts(L,M):
    cells = [(i,j) for i,y in enumerate(L)
             for j in range(i+(M[i] if i<len(M) else 0),i+y)]
    ideals = [0]
    for k,(i,j) in enumerate(cells):
        p = sum(1<<h for h,(a,b) in enumerate(cells)
                if (a==i and b<j) or (a<i and b==j))
        ideals += [m|(1<<k) for m in ideals if m&p==p]
    idx = {m:j for j,m in enumerate(ideals)}
    # Build edges AFTER all ideals exist: a step can add k to an
    # ideal already containing later, incomparable cells.
    edges = [[(j,idx[m|bit]) for j,m in enumerate(ideals)
              if not m&bit and m|bit in idx] for bit in (1<<k for k in range(len(cells)))]
    w = [0]*len(ideals)
    w[idx[0]] = 1
    end = idx[(1<<len(cells))-1]
    out = [w[end]]
    for t in range(1,len(cells)+1):
        for e in edges:
            for i,j in e:
                w[j] += w[i]
        out.append(w[end])
    return out

@cache
def weights(n):
    D = lcm(*range(1,n+1))
    return D,[(-1)**(j-1)*comb(n,j)*(D//j) for j in range(1,n+1)]

def linear(V):
    assert V[:2] == [0,1], V[:4]
    D,W = weights(len(V)-1)
    return Fraction(sum(v*w for v,w in zip(V[1:],W)),D)

def scaled_poly(V):
    n = len(V)-1
    d = []
    while V:
        d.append(V[0])
        V = [v-u for u,v in zip(V,V[1:])]
    p,mult = [d[-1]],1
    for k in range(n-1,-1,-1):
        mult *= k+1
        p = ([d[k]*mult-k*p[0]]+
             [p[j-1]-k*p[j] for j in range(1,len(p))]+[p[-1]])
    return p

def stop(L,M,j,val):
    print("NEGATIVE",L,M,"power",j,"coefficient",val,flush=True)
    raise SystemExit

stats = {}
def test(group,L,Ms):
    Ms = sorted(set(Ms))
    W = {}
    st = stats.setdefault(group,[0,0,None,0])
    for M,V in paths(L,Ms).items():
        n = len(V)-1
        z = W[M] = linear(V)
        st[0] += 1
        st[3] = max(st[3],n)
        if st[2] is None or z < st[2][0]:
            st[2] = (z,L,M)
        if z < 0:
            stop(L,M,1,z)
        if n <= 100:
            p = scaled_poly(V)
            assert p[0]==0 and p[1]==z*factorial(n)
            st[1] += 1
            for j,v in enumerate(p):
                if v<0:
                    stop(L,M,j,Fraction(v,factorial(n)))
    return W

for L,M in [((8,6,4,2),(3,1)),((5,4,3,2,1),(4,)),((9,8,6,4,2),(2,))]:
    V = paths(L,[M])[M]
    I = ideal_counts(L,M)
    assert V==I, (L,M,next((t,v,i) for t,(v,i) in enumerate(zip(V,I)) if v!=i))
    print("definition check",L,M,"P(0..3)",V[:4],"linear",linear(V),flush=True)

for r,amax in [(4,18),(6,12),(8,8),(10,5)]:
    group = "two-notch r="+str(r)
    for a in range(2,amax+1):
        L = tuple(a*i for i in range(r,0,-1))
        b0,b1 = L[3]+1,L[2]
        c0,c1 = (L[4] if r>4 else 0)+1,L[3]
        corners = list(product((b0,b1),(c0,c1)))
        Ms = (list(product(range(b0,b1+1),range(c0,c1+1))) if a<=5
              else corners+[((b0+b1)//2,(c0+c1)//2)])
        W = test(group,L,Ms)
        for (b,c),val in W.items():
            interp = sum(W[B,C]*(b1-b if B==b0 else b-b0)*
                         (c1-c if C==c0 else c-c0) for B,C in corners)
            assert val*(b1-b0)*(c1-c0)==interp,(r,a,b,c,val,interp)
        if a in (2,amax):
            print("corners r,a",r,a,[str(W[M]) for M in corners],flush=True)

for m in range(1,21):
    L = tuple(j*m for j in (5,4,3,2,1))
    W = test("five-row scaled",L,[(4*m+1-b,) for b in range(1,m+1)])
    assert len(set(W.values()))==1,(m,W)
    if m in (1,5,10,20):
        print("scaled m",m,"linear",next(iter(W.values())),flush=True)

for b in range(2,17):
    for gap in (6,10,20,40):
        a = b+gap
        L = (a+1,a,b+4,b+2,b)
        W = test("five-row cubic",L,[(m,) for m in range(2,b+1)])
        d = list(W.values())
        for _ in range(4):
            d = [v-u for u,v in zip(d,d[1:])]
        assert not any(d),(a,b,d)
for group,(n,f,best,dmax) in stats.items():
    z,L,M = best
    print(group,"shapes",n,"full polynomials",f,"max degree",dmax,
          "minimum linear",str(z),"at",L,M)
```
