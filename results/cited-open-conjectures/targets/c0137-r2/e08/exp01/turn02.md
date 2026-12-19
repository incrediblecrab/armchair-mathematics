```python
from pathlib import Path
import json
from fractions import Fraction as Q
from math import gcd
from collections import defaultdict
import sympy as s
import mpmath as mp

work = Path("/tmp/nicol-recip-amfme9zh")
rows = json.loads((work/"traces.json").read_text())
mp.mp.dps = mp.iv.dps = 215
t = s.Symbol("t")

def schur(f, num, den):
    p = [a*num**i*den**(len(f)-1-i) for i,a in enumerate(f)]
    while len(p)>1:
        a,b = p[-1],p[0]
        if a <= abs(b):
            return False
        p = [a*p[i]-b*p[-1-i] for i in range(1,len(p))]
        h = gcd(*p)
        p = [v//h for v in p]
    return True

def rat(x):
    return mp.mpf(int(x.p))/int(x.q)

def unit_angles(g,u):
    if not u:
        return []
    G = s.Poly.from_list(g,t,domain=s.ZZ)
    angles = []
    for (a,b),e in G.intervals(eps=s.Rational(1,10000),inf=-2,sup=2):
        assert e==1
        z = rat(a) if a==b else mp.findroot(lambda x: mp.polyval(g,x),
                                             (rat(a),rat(b)),tol=mp.mpf("1e-202"))
        angles.append(mp.acos(z/2)/(2*mp.pi))
    assert len(angles)==u
    return sorted(angles)

def cf_witness(theta,N):
    n,d = Q(mp.nstr(theta,205)).as_integer_ratio()
    p0,p1,q0,q1 = 0,1,1,0
    while q1 <= 2*N:
        a,r = divmod(n,d)
        p0,p1,q0,q1 = p1,a*p1+p0,q1,a*q1+q0
        n,d = d,r
    return p1,q1

def cert_angles(g,angles,N):
    prev = Q(0)
    out = []
    for theta in angles:
        p,q = cf_witness(theta,N)
        center, width = Q(p,q),Q(1,2*q*N)
        lo,hi = center-width,center+width
        assert prev < lo < hi < Q(1,2) and gcd(p,q)==1 and q>N
        prev = hi
        def sign(y):
            z = 2*mp.iv.cos(2*mp.iv.pi*mp.iv.mpf(y.numerator)/y.denominator)
            v = mp.iv.mpf(g[0])
            for c in g[1:]:
                v = v*z+c
            assert v>0 or v<0
            return 1 if v>0 else -1
        assert sign(lo) != sign(hi)
        out.append((p,q))
    return out

bounds = []
stats = defaultdict(list)
for g,f,u in rows:
    a,D = g[0],len(f)-1
    L = Q(2,3) if a==2 else Q(0)
    E = Q(0)
    k = None
    if D != 2*u:
        assert D-2*u==4
        k = 0
        while schur(f,2**k+1,2**k):
            k += 1
        # The four off-circle roots have radii r,r,1/r,1/r.
        # r >= 1+2^-k; |log |1-w^b|| <= (k+1)log 2 for |w|=1/r.
        L += Q(2,2**k+1)
        E = 4*(k+1)*Q(7,10)
    assert L>=Q(1,1000) and E<100
    angles = unit_angles(g,u)
    # Baker-Wuestholz for log z and log(-1), degree <=6, both
    # modified heights <10: |log |1-z^b|| < 10^20 log(3b).
    # At j>=10^80, sqrt(j/30)*L > E+6*10^20 log(3j);
    # sqrt(j)/log(3j) is increasing there. Thus R_j=1 implies j<10^80.
    N = 10**80
    history = []
    for step in range(6):
        cert = cert_angles(g,angles,N)
        # For b<=N, ||b theta|| >= 1/(2q), so |1-z^b| >= 2/q.
        error = E + 2*sum(Q(7*q.bit_length(),10) for p,q in cert)
        H = error/L
        history.append([N,cert,H.numerator,H.denominator])
        nextN = int(30*H**2)
        if nextN >= N or not u:
            break
        N = nextN
    bounds.append([k,history])
    stats[D,a,u].append((float(H),min(N,nextN),k))
(work/"bounds.json").write_text(json.dumps(bounds))
for key,vals in sorted(stats.items()):
    print(key,"count",len(vals),"max phi(j)/2^omega(j) bound",
          round(max(v[0] for v in vals),3),"max index bound",max(v[1] for v in vals),
          "max off-circle k",max((v[2] for v in vals if v[2] is not None),default=None))
print("certified bounds saved",len(bounds))
```
