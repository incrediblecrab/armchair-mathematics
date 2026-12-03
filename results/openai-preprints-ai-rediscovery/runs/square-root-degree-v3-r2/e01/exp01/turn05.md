```python
from math import comb
from collections import defaultdict, Counter

def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0

# Normalize an odd Boolean f by f(empty)=+1. N[j] counts disagreements,
# s=N[1], k=8*singletonSum. These are the monomial coefficients of
# q(p)=(1-h(1-2p))/2, where h(t)=a*t+b*t**3+c*t**5.
def layers(n, s, k):
    q = (0, s, 15-7*s-k, 18*s+4*k-50, 60-20*s-5*k, 8*s+2*k-24)
    return [sum(c*C(n-d,j-d) for d,c in enumerate(q)) for j in range(n+1)]

# A[j] counts disagreeing j-sets containing a particular coordinate.
# G(p)=E[Y(J+i)-Y(J)] is a quartic invariant under p -> 1-p, so
# G(p)=u+L*p*(1-p)+S*p**2*(1-p)**2. Its unnormalized layer sums are
# B[j]=A[j+1]+A[j]-N[j]. Its value at p=1/2 is fourierCoeff f {i}.
def row(n, N, u, v, w):
    m = n-1
    L = v+u-N[1]-m*u
    Q = w+v-N[2]-C(m,2)*u-(m-1)*L
    S = L+Q
    g = (u,L,Q,-2*S,S)
    A = [0]
    for j in range(n):
        B = sum(c*C(m-d,j-d) for d,c in enumerate(g))
        A.append(N[j]-A[-1]+B)
    assert A[1:4] == [u,v,w]
    return A+[16*u+4*L+S]

# For each u and v, the feasible integer w form an interval:
# all A[j] and the singleton coefficient are affine in (u,v,w).
def row_intervals(n, N, amin, amax):
    m = n-1
    base = row(n,N,0,0,0)
    du,dv,dw = ([b-a for a,b in zip(base,row(n,N,*x))]
                for x in [(1,0,0),(0,1,0),(0,0,1)])
    bounds = [(max(0,N[j]-C(m,j)), min(N[j],C(m,j-1))) for j in range(n+1)]
    bounds.append((amin,amax))
    out = [[],[]]
    for u in (0,1):
        for v in range(bounds[2][0],bounds[2][1]+1):
            lo,hi = bounds[3]
            for a,b,c,d,(mn,mx) in zip(base,du,dv,dw,bounds):
                y = a+b*u+c*v
                if d < 0:
                    y,d,mn,mx = -y,-d,-mx,-mn
                if d:
                    lo = max(lo,-((y-mn)//d))
                    hi = min(hi,(mx-y)//d)
                elif not mn <= y <= mx:
                    break
                if lo > hi:
                    break
            else:
                out[u].append((v,lo,hi))
    return out

# Check the particular 15-bit example, without assuming aligned coefficients.
N = layers(15,1,18)
assert N[:8] == [0,1,4,1,14,251,1102,2583]
assert not row_intervals(15,N,-16,16)[0]
print("15-bit example: no feasible conditional row with u=0 (14 are required).")
# The obstruction needs only layer 4. This identity also holds for the
# average of the two opposite-corner rows of a non-odd quintic, because
# averaging its coordinate derivative with its reflection kills odd powers.
for u,v,w in [(0,0,0),(1,0,0),(0,1,0),(0,0,1)]:
    assert row(15,N,u,v,w)[4] == 156*u+15-44*v+9*w

def merge(xs):
    ans = []
    for l,h in sorted(xs):
        if ans and l <= ans[-1][1]+1:
            ans[-1] = (ans[-1][0],max(ans[-1][1],h))
        else:
            ans.append((l,h))
    return ans

# Exact integer feasibility of n rows matching all the coordinate marginals.
# It suffices to match sums of u,v,w: the other A[j] are affine.
def pack(n,N,rows):
    s = N[1]
    seq = [1]*s+[0]*(n-s)
    if any(not rows[u] for u in set(seq)):
        return None
    V,W = 2*N[2],3*N[3]
    tables = [{0:[(0,0)]}]
    for pos,u in enumerate(seq):
        rest = Counter(seq[pos+1:])
        vmin = V-sum(r*max(t[0] for t in rows[b]) for b,r in rest.items())
        vmax = V-sum(r*min(t[0] for t in rows[b]) for b,r in rest.items())
        wmin = W-sum(r*max(t[2] for t in rows[b]) for b,r in rest.items())
        wmax = W-sum(r*min(t[1] for t in rows[b]) for b,r in rest.items())
        nxt = defaultdict(list)
        for old,intervals in tables[-1].items():
            for v,lo,hi in rows[u]:
                if vmin <= old+v <= vmax:
                    for L,H in intervals:
                        a,b = max(wmin,L+lo),min(wmax,H+hi)
                        if a <= b:
                            nxt[old+v].append((a,b))
        if not nxt:
            return None
        tables.append({v:merge(iv) for v,iv in nxt.items()})
    if not any(l <= W <= h for l,h in tables[-1].get(V,[])):
        return None
    result = []
    for pos in reversed(range(n)):
        u = seq[pos]
        choice = next((v,max(lo,W-H)) for v,lo,hi in rows[u]
                      for L,H in tables[pos].get(V-v,[])
                      if max(lo,W-H) <= min(hi,W-L))
        v,w = choice
        result.append((u,v,w))
        V,W = V-v,W-w
    assert (V,W) == (0,0)
    return result

def expected_abs_num(n):
    return n*C(n-1,(n-1)//2)

# A putative amplifier can have its input signs reflected to align all
# nonzero singleton coefficients. Output negation then normalizes the
# corner but might make all the aligned coefficients negative.
def search():
    for n in range(5,25):
        kmax = 8*expected_abs_num(n)//(2**(n-1))
        profiles = 0
        for ak in range(18,kmax+1):
            for k in (ak,-ak):
                for s in range(n+1):
                    N = layers(n,s,k)
                    if any(not 0 <= a <= C(n,j) for j,a in enumerate(N)):
                        continue
                    assert all(N[n-j] == C(n,j)-a for j,a in enumerate(N))
                    profiles += 1
                    # Try small caps first to obtain a better witness, but
                    # the last cap 16 is the unconditional |coefficient|<=1.
                    for cap in sorted({4,8,16}):
                        amin,amax = (0,cap) if k>0 else (-cap,0)
                        rows = row_intervals(n,N,amin,amax)
                        witness = pack(n,N,rows)
                        if witness is None:
                            continue
                        R = [row(n,N,*t) for t in witness]
                        for r in R:
                            assert amin <= r[-1] <= amax
                            assert all(0 <= r[j] <= C(n-1,j-1) and
                                       0 <= N[j]-r[j] <= C(n-1,j)
                                       for j in range(n+1))
                        assert all(sum(r[j] for r in R)==j*N[j] for j in range(n+1))
                        assert sum(r[-1] for r in R)==2*k
                        alpha = sorted((abs(r[-1]) for r in R),reverse=True)
                        bad = [j for j in range(1,n+1)
                               if sum(alpha[:j])*2**(j-1)>16*expected_abs_num(j)]
                        print("first feasible arity, k, s:",n,k,s)
                        print("lower layers:",N[:n//2+1])
                        print("(u,v,w,16*a_i): multiplicities",
                              sorted(Counter((*t,r[-1]) for t,r in zip(witness,R)).items()))
                        print("subset first-moment violations (subset sizes):",bad)
                        return
        print("n =",n,"diagonal profiles =",profiles,"no aligned conditional witness")
search()
```
