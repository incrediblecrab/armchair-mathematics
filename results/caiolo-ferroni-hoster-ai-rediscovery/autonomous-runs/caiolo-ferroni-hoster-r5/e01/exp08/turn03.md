```python
from math import comb, factorial, prod
from fractions import Fraction
from collections import Counter

# Convert values at 0,...,d into ordinary monomial coefficients.
def coefficients(v):
    a = []
    while v:
        t, r = divmod(v[0], factorial(len(a)))
        assert r == 0
        a.append(t)
        v = [y-x for x,y in zip(v,v[1:])]
    p = [a.pop()]
    while a:
        i = len(a)-1
        p = [x-i*y for x,y in zip([0]+p,p+[0])]
        p[0] += a.pop()
    return p

ranks = [[i+1 for i in range(5) if t >> i & 1] for t in range(32)]
stable = [0,1,2,4,8,5,9,10]
W = [[sum((-1)**((31^s).bit_count()-t.bit_count())
          for s in stable if s.bit_count()==h and not (s&t))
      for t in range(32)] for h in range(3)]

def prepare(q):
    Q = q**10 * prod(q**j-1 for j in range(1,6))
    w = {}
    for t,r in enumerate(ranks[1:],1):
        a,k = r[0],r[-1]
        gaps = [v-u for u,v in zip([0]+r,r)]
        d = q**comb(k,2) * prod(q**j-1 for b in gaps for j in range(1,b+1))
        m,rem = divmod(Q,d)
        assert not rem
        v = w.setdefault((a,k),[0]*3)
        for h in range(3):
            v[h] += m*W[h][t]
    return Q,w

def gamma_scaled(q,C,N,Q,w):
    K = Q*C**5
    g = [v[0]*K for v in W]
    for a in range(1,6):
        p = C**(5-a)*(C**a*prod(N-q**j for j in range(a))
                      -prod(N-C*q**j for j in range(a)))
        for k in range(a,6):
            if k>a:
                p *= N-q**(k-1)
            for h,b in enumerate(w[a,k]):
                g[h] += b*p
    return g

# Variables U=q-2, Z=C-q, Y=N-q^6. Q/d is a polynomial of degree
# <=25-k(k+1)/2, so every scaled gamma has U-degree at most
# max_{0<=k<=5}(25-k(k+1)/2+5+6k)=45. Z,Y degrees are <=5.
# Compute D and 4D-g1^2 in the ordinary power basis; nonnegative
# coefficients now certify the continuous half-line, not just integers.
lines = {(b,c,h):[] for b in range(11) for c in range(11) for h in range(2)}
edge = [[],[],[]]
for q in range(2,94):
    Q,w = prepare(q)
    columns = {(c,h):[] for c in range(11) for h in range(2)}
    for z in range(11):
        rows = [[],[]]
        for y in range(11):
            C,N = q+z,q**6+y
            g0,g1,g2 = gamma_scaled(q,C,N,Q,w)
            D = g1*g1-4*g0*g2
            rows[0].append(D)
            rows[1].append(4*D-g1*g1)
            if z==y==0:
                for vals,v in zip(edge,(g0,g1,g2)):
                    t,r = divmod(v,Q*C**5)
                    assert not r
                    vals.append(t)
        for h in range(2):
            for c,v in enumerate(coefficients(rows[h])):
                columns[c,h].append(v)
    for (c,h),seq in columns.items():
        for b,v in enumerate(coefficients(seq)):
            lines[b,c,h].append(v)

stats = [Counter(),Counter()]
negative = [[],[]]
origin = [None,None]
degrees = [[0]*3 for _ in range(2)]
for (b,c,h),v in lines.items():
    p = coefficients(v)
    assert p[91]==0
    for a,n in enumerate(p[:91]):
        sign = (n>0)-(n<0)
        stats[h][sign] += 1
        if n:
            degrees[h] = list(map(max,degrees[h],(a,b,c)))
        if n<0 and len(negative[h])<5:
            negative[h].append((a,b,c,n))
        if a==b==c==0:
            origin[h]=n
for h,name in enumerate(("K^2 D","K^2 (4D-g1^2)")):
    print(name, "coefficient signs",dict(stats[h]),"degrees",degrees[h],
          "constant",origin[h],"first negative terms",negative[h])

lc = []
for vals in edge:
    p = coefficients(vals)
    while p[-1]==0:
        p.pop()
    lc.append((len(p)-1,p[-1]))
print("n=6,s=5: degrees and leading coefficients of unscaled gammas in q:",lc)
if lc[0][0]+lc[2][0] == 2*lc[1][0]:
    print("lim D/g1^2 as q grows:",1-Fraction(4*lc[0][1]*lc[2][1],lc[1][1]**2))
```
