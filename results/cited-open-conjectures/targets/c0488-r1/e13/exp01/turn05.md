```python
from math import comb
from functools import cache
from itertools import combinations, combinations_with_replacement
from fractions import Fraction

U = (1,5,15,30,45,51,45,30,15,5,1)
shown = (1,5,15,25,30,26,16,7,0,0,0)
corner = (1,5,15,11,11,12,12,7,0,0,0)

@cache
def mac(i,n):
    if i == 0:
        return 5*bool(n)
    out = 0
    for k in range(i,0,-1):
        if not n:
            break
        t = k
        while comb(t+1,k) <= n:
            t += 1
        n -= comb(t,k)
        out += comb(t+1,k+1)
    return out

@cache
def lex(h):
    A = [[0]*16 for _ in range(6)]
    A[0][0] = 1
    for d in range(1,12):
        lo = h[d] if d <= 10 else 0
        hi = mac(d-1,h[d-1])
        mons = list(reversed(list(combinations_with_replacement(range(5),d))))
        assert 0 <= lo <= hi <= len(mons)
        for g in mons[lo:hi]:
            for i in range(1,6):
                A[i][d+i-1] += comb(g[-1],i-1)
    return A

def best_column(L,M,j,q):
    # Residual B and reflected C at this shift differ by z. DP over the
    # adjacent cancellation counts, minimizing total surviving entries.
    m,r = divmod(j,3)
    z = [0]*5
    if not r:
        if 1 <= m <= 5:
            z[m-1] += comb(5,m)-q
        if 0 <= m < 5:
            z[m] -= q

    @cache
    def dp(i,xprev,yprev):
        if i == 5:
            return (0,(),()) if xprev == yprev == 0 else None
        l,mv = L[i]-xprev,M[i]-yprev
        if min(l,mv)<0:
            return None
        vals = (12*int(j==3),) if i==0 else range(max(0,z[i]),min(l,mv+z[i])+1)
        best = None
        for b in vals:
            c = b-z[i]
            if not (0<=b<=l and 0<=c<=mv):
                continue
            if i==0 and c != 7*int(j==3):
                continue
            x,y = l-b,mv-c
            if i<4 and (x>L[i+1] or y>M[i+1]):
                continue
            tail = dp(i+1,x,y)
            if tail is not None:
                obj = (b+c+tail[0],(b,)+tail[1],(c,)+tail[2])
                if best is None or obj<best:
                    best = obj
        return best
    return dp(0,0,0)

def f_vectors(v):
    edge = sorted(combinations(range(v),2),key=lambda p:p[::-1])
    for e in range(len(edge)+1):
        G = set(edge[:e])
        mt = sum(all(p in G for p in combinations(t,2)) for t in combinations(range(v),3))
        for f in range(mt+1):
            yield (1,v,e,f,0,0)

def verify(T,H):
    L = lex(H)
    for j in range(16):
        inc = 0
        for i in range(6):
            inc = L[i][j]-T.get((i,j),0)-inc
            assert inc>=0
        assert inc==0
        assert sum((-1)**i*T.get((i,j),0) for i in range(6)) == sum(
            (-1)**i*comb(5,i)*H[j-i] for i in range(6) if 0<=j-i<=10)

def pure_greedy(T):
    # Optional independent consistency check on this particular numerical
    # pair, not a rejection test on a cap. Use exact rational arithmetic.
    S = {k:Fraction(n) for k,n in T.items() if n}
    terms = 0
    while S:
        ds = [min((j for i,j in S if i==k),default=None) for k in range(6)]
        if None in ds or any(a>=b for a,b in zip(ds,ds[1:])):
            return False,terms
        den = []
        for i,d in enumerate(ds):
            z = 1
            for k,e in enumerate(ds):
                if i!=k:
                    z *= abs(d-e)
            den.append(z)
        fac = min(S[i,d]*den[i] for i,d in enumerate(ds))
        for i,d in enumerate(ds):
            S[i,d] -= fac/den[i]
            if not S[i,d]:
                del S[i,d]
        terms += 1
    return True,terms

def check(h):
    hb = tuple(u-y for u,y in zip(U,reversed(h)))
    L,M = lex(hb),lex(h)
    @cache
    def col(j,q):
        return best_column(tuple(L[i][j] for i in range(1,6)),
                           tuple(M[6-i][15-j] for i in range(1,6)),j,q)
    out = []
    for Q in f_vectors(5):
        jj = [(j,col(j,Q[5-j//3] if j%3==0 else 0)) for j in range(1,16)]
        if any(s is None for j,s in jj):
            continue
        B,C = {(0,0):1},{(0,0):1}
        for j,(_,bs,cs) in jj:
            B.update({(i,j):n for i,n in enumerate(bs,1) if n})
            C.update({(6-i,15-j):n for i,n in enumerate(cs,1) if n})
        verify(B,hb)
        verify(C,h)
        out.append((sum(B.values())+sum(C.values()),Q,B,C,pure_greedy(B),pure_greedy(C)))
    assert out
    rankpairs = [(q[2],q[3]) for _,q,*_ in out]
    pure = [s for s in out if s[-1][0] and s[-2][0]]
    print("hC",h,"length",sum(h),"hB",hb,"length",sum(hb))
    print("Allowed (q2,q3) with q1=5, q4=q5=0:",len(out),
          {e:[f for a,f in rankpairs if a==e] for e in sorted({a for a,f in rankpairs})})
    print("Rank patterns whose chosen sparsest pair passed both rational pure-cone checks:",len(pure))
    obj,q,B,C,pb,pc = min(pure or out,key=lambda s:(s[0],s[1]))
    print("Selected q, total Betti rank, pure checks:",q,obj,pb,pc)
    for name,T in (("B",B),("C",C)):
        print(name,[[ (j,T[i,j]) for k,j in sorted(T) if k==i ] for i in range(1,6)])
for h in (shown,corner):
    check(h)
```
