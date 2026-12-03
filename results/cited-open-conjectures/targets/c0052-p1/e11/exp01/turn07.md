```python
from collections import Counter
from functools import cache
from math import comb
import sympy as sp

t = sp.Symbol("t")

@cache
def move(s, r, H):
    a,b,c = s
    out = Counter()
    def put(i,j,k,m):
        if m and 2*i+j+k <= H:
            out[i,j,k] += m
    if r == 1:
        for i,j,k,m in (
            (a-1,b+1,c+1,a), (a,b-1,c+1,b), (a+1,b-1,c+1,b),
            (a,b+1,c-1,c), (a+1,b+1,c-1,c), (a,b+1,c,1)
        ):
            put(i,j,k,m)
    else:
        # Store 2*T2.
        for u,m in move(s,1,H):
            for v,h in move(u,1,H):
                out[v] += m*h
        for i,j,k,m in (
            (a-1,b+2,c,a),(a,b+2,c,a),(a-1,b,c+2,a),(a,b,c+2,a),
            (a,b,c,b+c),(a+1,b,c,2*(b+c)),(a+2,b,c,b+c),
            (a,b,c+2,b),(a,b+2,c,c),(a,b,c+1,1),(a+1,b,c+1,1),(a,b+2,c,1)
        ):
            put(i,j,k,m)
    return tuple(out.items())

def points(d,e):
    qs = (2*d+2*e, 2*d+2*e-1)
    P = [sp.Poly.from_list([comb(q,b) for b in range(e,q+1,2)][::-1],t)
         for q in qs]
    R = sp.intervals(P,strict=True,eps=sp.Rational(1,10**6))
    order = [next(iter(owners)) for _,owners in R]
    assert len(R)==sum(f.degree() for f in P)
    assert all(a!=b for a,b in zip(order,order[1:]))
    pts = [None]
    for ((_,l),_),((h,_),_) in zip(R,R[1:]):
        lo,hi=(2*l+h)/3,(l+2*h)/3
        den=1
        while int(sp.floor(lo*den))+1 >= hi*den:
            den += 1
        pts.append((int(sp.floor(lo*den))+1,den))
    pts.append((0,1))
    return qs,P,pts,order

def threshold(q,e,f,pts,cap):
    # For this class separately, the only initially nonzero backwards
    # evaluations are on C_q={(0,b,q-b)}. On C_q the two maps commute.
    S = [(a,b,c) for a in range(q//2+1)
         for b in range(q-2*a+1) for c in range(q-2*a-b+1)]
    idx = {s:i for i,s in enumerate(S)}
    core = [idx[0,b,q-b] for b in range(q+1)]
    cores = set(core)
    maps = {r:[[(idx[u],m*(q+1 if r==1 else 1)) for u,m in move(s,r,q)]
               for s in S] for r in (1,2)}
    L=q*(q+1)
    D=int(f.degree())
    width=len(pts)
    zero=(0,)*width
    A=[zero]*len(S)
    for b in range(e,q+1,2):
        j=b//2
        v=[]
        for pt in pts:
            if pt is None:
                v.append(int(j==D))
            else:
                x,y=pt
                sg=int(sp.sign(f.eval(sp.Rational(x,y))))
                assert sg
                v.append(sg*x**j*y**(D-j))
        A[core[b]]=tuple(v)
    # R[b][k]=[u^k](1-u)^b(1+u)^(q-b). These diagonalize both
    # Hamming-weight walks. Fourier coefficients below are scaled by 2^q.
    R=[[sum((-1)**j*comb(b,j)*comb(q-b,k-j)
            for j in range(max(0,k-q+b),min(b,k)+1))
        for k in range(q+1)] for b in range(q+1)]
    C=[[sum(R[k][b]*A[core[b]][j] for b in range(q+1))
        for j in range(width)] for k in range(q+1)]
    assert min(C[0])>0 and C[-1]==[(-1)**e*x for x in C[0]]
    assert all(sum(R[b][k]*C[k][j] for k in range(q+1))==(1<<q)*A[core[b]][j]
               for b in range(q+1) for j in range(width))
    ev1=[(q+1)*(q-2*k) for k in range(q+1)]
    ev2=[(q-2*k)**2+q for k in range(q+1)]

    # Check the eigenvalue formulas against the actual transfer arrays.
    for r,ev in ((1,ev1),(2,ev2)):
        for b,i in enumerate(core):
            assert all(u in cores for u,m in maps[r][i])
            for k in range(q+1):
                assert sum(m*R[S[u][1]][k] for u,m in maps[r][i])==ev[k]*R[b][k]

    powers=[1]*(q+1)
    rates=list(map(max,map(abs,ev1),ev2))
    peak=1
    core_at=None
    for steps in range(1,cap+1):
        peak*=L
        powers=[v*m for v,m in zip(powers,rates)]
        B=[]
        for i,(a,b,c) in enumerate(S):
            choices=[]
            for r in (1,2):
                if steps==1 and (b+r)%2!=e:
                    continue
                v=[0]*width
                for u,m in maps[r][i]:
                    h=A[u]
                    if h!=zero:
                        for j,z in enumerate(h):
                            v[j]+=m*z
                choices.append(v)
            B.append(tuple(map(min,zip(*choices))))
        # For a suffix with h singletons, core modes k have eigenvalue
        # ev1[k]^h ev2[k]^(steps-h). The k=0,q terms add at the compatible
        # parity. Clamp the lower envelope to this certified Fourier bound.
        for b,i in enumerate(core):
            v=list(B[i])
            for j in range(width):
                err=sum(abs(R[b][k]*C[k][j])*powers[k] for k in range(1,q))
                bound=2*C[0][j]*peak-err
                v[j]=max(v[j],-((-bound)//(1<<q)))
            B[i]=tuple(v)
        A=B
        if core_at is None and all(min(A[i])>0 for i in core):
            core_at=steps
        if all(min(v)>0 for v in A):
            return steps,core_at,len(S)
    return None,core_at,len(S)

for d,e in ((3,0),(3,1),(4,0),(4,1),(5,0),(5,1),(6,0),(6,1)):
    qs,P,pts,order=points(d,e)
    print("formal degree, parity",d,e,"rational separators",pts,
          "interval owners (0=E,1=O)",order,flush=True)
    results=[threshold(q,e,f,pts,160) for q,f in zip(qs,P)]
    print("  (all states positive at block count, core positive at, #states), E and O:",
          results,flush=True)
    if all(k is not None for k,_,_ in results):
        print("  strict interlacing for every word with at least",
              max(k for k,_,_ in results),"blocks",flush=True)
```
