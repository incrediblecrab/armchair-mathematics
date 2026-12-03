```python
from math import comb, factorial, prod

cuts = {
    3: [3,22],
    4: [5,25,17,51,109],
    5: [7,25,73,56,115,204,162,262],
    6: [7,28,77,56,121,211,169,271,401,342,481],
    7: [9,31,81,61,121,218,177,271,411,353,493,664,589,766],
    8: [9,31,85,61,127,218,177,280,411,595,493,665,883,767,993,886,1117],
}
K = max(map(len, cuts.values())) + 1
N = max(map(max, cuts.values()))

# In Gessel's determinant substitute w=1/z, v=I_1(2z)/I_0(2z)
# and factor out I_0(2z)^k. The remaining entries are polynomials
# T_0=1, T_1=v, T_{a+1}=T_{a-1}-a*w*T_a.
def bareiss(a):
    a = [r[:] for r in a]
    sign, prev = 1, 1
    for i in range(len(a)-1):
        pivot = next((j for j in range(i,len(a)) if a[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            a[i],a[pivot] = a[pivot],a[i]
            sign = -sign
        for j in range(i+1,len(a)):
            for h in range(i+1,len(a)):
                a[j][h] = (a[i][i]*a[j][h]-a[j][i]*a[i][h])//prev
        prev = a[i][i]
    return sign*a[-1][-1]

def dets(w,v):
    t = [1,v]
    for a in range(1,K-1):
        t.append(t[-2]-a*w*t[-1])
    old, cur = [1]*(K+1),t
    ans = [1,1]
    for k in range(1,K):
        nxt = []
        for j in range(K-k):
            if old[j]:
                num = cur[j]**2-cur[abs(j-1)]*cur[j+1]
                q,r = divmod(num,old[j])
                assert r == 0
            else:
                q = bareiss([[t[abs(j+a-b)] for b in range(k+1)]
                             for a in range(k+1)])
            nxt.append(q)
        old,cur = cur,nxt
        ans.append(cur[0])
    return ans

# Integer polynomial interpolation at consecutive nodes starting at 2.
def interp(vals):
    dif, fac = [],1
    while vals:
        q,r = divmod(vals[0],fac)
        assert r == 0
        dif.append(q)
        vals = [b-a for a,b in zip(vals,vals[1:])]
        fac *= len(dif)
    p = []
    for i in reversed(range(len(dif))):
        off = 2+i
        p = [dif[i]-off*p[0]] + [a-off*b for a,b in zip(p,p[1:])] + [p[-1]] if p else [dif[i]]
    return p

# deg_v <= k; deg_w <= sum_{i=1}^{k-1} 2 min(i,k-i)
# since a permutation crosses the cut after i at most that many times.
cap = lambda k: k*k//2
samples = [[dets(w,v) for w in range(2,cap(K)+3)] for v in range(2,K+3)]
check = dets(-3,-2)
P = [[0]*(N+1)]
prev_u = [1]+[0]*N
for k in range(1,K+1):
    by_v = [interp([samples[h][l][k] for l in range(cap(k)+1)])
            for h in range(k+1)]
    poly = [interp(list(col)) for col in zip(*by_v)]
    assert sum(c*(-3)**l*(-2)**h for l,p in enumerate(poly)
               for h,c in enumerate(p)) == check[k]
    while not any(poly[-1]):
        poly.pop()
    terms = [[(h,c) for h,c in enumerate(p) if c] for p in poly]
    L = len(terms)-1

    # G[s,h] = s! [z^s] I_0(2z)^(k-h) I_1(2z)^h.
    # I_0'=2I_1, I_1'=2I_0-I_1/z, with derivatives in z.
    G = [[1]+[0]*(k+1)]
    for s in range(1,2*N+L+1):
        prev = G[-1]
        g = [0]*(k+2)
        for h in range(s%2,k+1,2):
            g[h],rem = divmod(2*s*((k-h)*prev[h+1]+h*prev[h-1]),s+h)
            assert rem == 0
        G.append(g)
    u = []
    central = 1
    for n in range(N+1):
        acc = 0
        for l,terms_l in enumerate(terms):
            g = G[2*n+l]
            acc = acc*(2*n+l) + sum(c*g[h] for h,c in terms_l)
        den = central*prod(range(2*n+1,2*n+L+1))
        val,rem = divmod(acc,den)
        assert rem == 0 and prev_u[n] <= val <= k**(2*n)
        if n <= k:
            assert val == factorial(n)
        if k == 2:
            assert val == central//(n+1)
        u.append(val)
        central = central*(4*n+2)//(n+1)
    P.append([a-b for a,b in zip(u,prev_u)])
    prev_u = u
    del G

# Independent RSK check: compute f^lambda by deleting a corner.
shapes = {():1}
for t in range(1,K+1):
    nxt = {}
    for shape,f in shapes.items():
        for i in range(len(shape)+1):
            if i == len(shape):
                new = shape+(1,)
            elif i == 0 or shape[i-1] > shape[i]:
                new = shape[:i]+(shape[i]+1,)+shape[i+1:]
            else:
                continue
            nxt[new] = nxt.get(new,0)+f
    shapes = nxt
    for j in range(1,K+1):
        assert P[j][t] == sum(f*f for a,f in shapes.items() if a[0]==j)
print("Gessel rows: n <=",N,"LIS <=",K,"; independent RSK agreement through",K)

def conv(t,n,d):
    return sum(P[i][t]*P[d-i][n] for i in range(1,t+1) if 1 <= d-i <= n)

total = [0]*4
worst = None
for m,cs in cuts.items():
    counts = [0]*4  # positive, zero, negative, n>300
    smallest = None
    for d,cut in enumerate(cs,3):
        for n in range(m,cut):
            A = conv(m-1,n+1,d)
            B = conv(m,n,d)
            D = A-B
            counts[0 if D>0 else 1 if D==0 else 2] += 1
            if D < 0:
                print("COUNTEREXAMPLE",m,n,d,A,B,D)
                raise SystemExit
            if D > 0 and (smallest is None or D < smallest[0]):
                smallest = (D,n,d,A,B)
            if n > 300:
                counts[3] += 1
                assert B > 0
                if worst is None or A*worst[1] < B*worst[0]:
                    worst = A,B,m,n,d
    total = [a+b for a,b in zip(total,counts)]
    print("m",m,"counts",counts,"minimum positive (D,n,d,A,B)",smallest)
print("TOTAL",total)
if worst:
    A,B,m,n,d = worst
    print("smallest A/B beyond 300 at", (m,n,d),
          "floor(10^6 A/B)",10**6*A//B,"exact equality at floor?",(10**6*A)%B==0)
```
